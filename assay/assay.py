"""Assay: check submitted solutions to precisely stated chemistry problems.

usage:
  python assay.py check <problem.json> <submission>   check one submission, append the result to results.jsonl
  python assay.py selftest                             run the built-in checks
  python assay.py build-chemlean                       compile ../ChemLean (needed once before level-1 checks)

Problem file (JSON):
  id         short unique name, e.g. "lj38"
  level      1 = Lean proof, 2 = certified numbers, 3 = pinned calculation
  checker    name of a function in CHECKERS below
  statement  the problem in one precise sentence
  params     whatever the checker needs (numbers as strings, so they stay exact)
  status     "open" or "solved"
  source     where the problem / current record comes from

Rule: a checker recomputes everything from the submitted object and never trusts numbers in a submission.
"""
import functools, hashlib, json, math, os, re, subprocess, sys, tempfile, time
from fractions import Fraction
from pathlib import Path

PREC = 128  # bits after the binary point for the certified energy interval


# ---------- level 2: Lennard-Jones cluster energy ----------

def read_xyz(text):
    """Parse an XYZ file into (element symbols, exact rational coordinates).
    Decimal strings stay exact (Fraction("1.5") == 3/2)."""
    lines = text.strip().splitlines()
    n = int(lines[0])
    symbols, atoms = [], []
    for line in lines[2:2 + n]:
        parts = line.split()
        if len(parts) != 4:
            raise ValueError(f"bad atom line: {line!r}")
        symbols.append(parts[0].capitalize())
        atoms.append(tuple(Fraction(c) for c in parts[1:]))  # Fraction rejects nan/inf
    if len(atoms) != n:
        raise ValueError(f"header says {n} atoms, found {len(atoms)}")
    return symbols, atoms


def lj_energy_bounds(atoms):
    """Certified interval [lo, hi] (as Fractions) containing the exact LJ energy, reduced units (epsilon = sigma = 1).

    Coordinates are scaled to integers by their common denominator D, so each squared distance is s / D^2 with s
    an integer and each pair term 4(D^12/s^6 - D^6/s^3) is an exact rational. Each term is rounded down to a
    multiple of 2^-PREC with integer floor division; the true sum lies within npairs * 2^-PREC above that.
    """
    d = math.lcm(*(c.denominator for a in atoms for c in a))
    pts = [tuple(int(c * d) for c in a) for a in atoms]
    d6, d12, scale = d ** 6, d ** 12, 1 << PREC
    lo, pairs = 0, 0
    for i in range(len(pts)):
        xi, yi, zi = pts[i]
        for j in range(i + 1, len(pts)):
            xj, yj, zj = pts[j]
            s = (xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2
            if s == 0:
                raise ValueError(f"atoms {i} and {j} coincide")
            s3 = s ** 3
            lo += (4 * (d12 - d6 * s3) * scale) // (s3 * s3)  # floor, also correct for negative terms
            pairs += 1
    # ponytail: O(N^2) pure-Python big-int loop, fine to ~1000 atoms; vectorise or use python-flint beyond that
    return Fraction(lo, scale), Fraction(lo + pairs, scale)


def record_verdict(value, record, tol, goal):
    """Compare a value with a record. goal is "min" (lower is better) or "max"."""
    better = value < record - tol if goal == "min" else value > record + tol
    return "new_record" if better else "matches_record" if abs(value - record) <= tol else "worse_than_record"


def check_lj_energy(params, submission_text):
    _, atoms = read_xyz(submission_text)
    n = int(params["n"])
    if len(atoms) != n:
        return {"verdict": "invalid", "reason": f"expected {n} atoms, got {len(atoms)}"}
    lo, hi = lj_energy_bounds(atoms)
    record, tol = Fraction(params["record"]), Fraction(params["tolerance"])
    if hi < record - tol:
        verdict = "new_record"  # certainly below the record, by more than the record's rounding
    elif lo <= record + tol:
        verdict = "matches_record"
    else:
        verdict = "worse_than_record"
    return {"verdict": verdict, "energy": f"{float((lo + hi) / 2):.9f}",
            "energy_interval_width": f"{float(hi - lo):.1e}", "record": params["record"]}


# ---------- level 1: Lean proof against a ChemLean statement ----------

# Machine-specific paths live in config.json next to this file (git-ignored; see config.example.json).
_config_file = Path(__file__).with_name("config.json")
CONFIG = json.loads(_config_file.read_text(encoding="utf-8")) if _config_file.exists() else {}

# Mathlib is borrowed from an already-built Lake project with the same toolchain.
MATHLIB_PROJECT = Path(os.environ.get("ASSAY_MATHLIB_PROJECT") or CONFIG.get("mathlib_project") or "")
CHEMLEAN = Path(__file__).resolve().parent.parent / "ChemLean"
CHEMLEAN_BUILD = CHEMLEAN / ".build"
CHEMLEAN_MODULES = ["Problem", "Indices", "Compute", "Molecule", "Statements"]  # in dependency order
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


@functools.cache
def lean_env():
    """(lean executable, LEAN_PATH) of the Mathlib project, plus ChemLean's build dir."""
    if not (MATHLIB_PROJECT / "lean-toolchain").exists():
        sys.exit("Set mathlib_project in assay/config.json (or ASSAY_MATHLIB_PROJECT) to a built Lake project with Mathlib.")
    toolchain = (MATHLIB_PROJECT / "lean-toolchain").read_text().strip()  # e.g. leanprover/lean4:v4.33.1
    lean = Path.home() / ".elan" / "toolchains" / toolchain.replace("/", "--").replace(":", "---") / "bin" / "lean"
    out = subprocess.run(["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
                         cwd=MATHLIB_PROJECT, capture_output=True, text=True, check=True).stdout.strip()
    return str(lean), out + os.pathsep + str(CHEMLEAN_BUILD)


def run_lean(file, extra_path=None, olean=None, root=None, timeout=900):
    lean, path = lean_env()
    env = {**os.environ, "LEAN_PATH": path + (os.pathsep + str(extra_path) if extra_path else "")}
    cmd = [lean, str(file)] + (["-o", str(olean)] if olean else []) + (["-R", str(root)] if root else [])
    return subprocess.run(cmd, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace",
                          timeout=timeout)


def build_chemlean():
    for m in CHEMLEAN_MODULES:
        out = CHEMLEAN_BUILD / "ChemLean" / f"{m}.olean"
        out.parent.mkdir(parents=True, exist_ok=True)
        r = run_lean(CHEMLEAN / "ChemLean" / f"{m}.lean", olean=out, root=CHEMLEAN)
        if r.returncode != 0:
            sys.exit(f"ChemLean.{m} failed:\n{r.stdout}{r.stderr}")
        print(f"built ChemLean.{m}")


def check_lean_proof(params, submission_text):
    """The submission is a Lean file that imports ChemLean and defines `Assay.solution : ChemLean.<statement>`.
    It is compiled as its own module, then a separate file checks the type and the axioms, so nothing the
    submission declares (namespaces, local notation) can change how the statement is read."""
    if "skipKernelTC" in submission_text:  # ponytail: text blocklist; replay with lean4checker for adversarial use
        return {"verdict": "invalid", "reason": "submission disables kernel checking"}
    statement = params["statement"]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "AssaySubmission.lean").write_text(submission_text.replace("\r\n", "\n"), encoding="utf-8", newline="\n")
        r = run_lean(tmp / "AssaySubmission.lean", olean=tmp / "AssaySubmission.olean", root=tmp, extra_path=tmp)
        if r.returncode != 0:
            return {"verdict": "invalid", "reason": "submission does not compile", "lean_output": (r.stdout + r.stderr)[-2000:]}
        # A solution proves the statement (line 3) or its negation, a disproof (line 4). Both are tried in one
        # Lean run, since loading Mathlib dominates the time; the line of each error says which one failed.
        (tmp / "AssayCheck.lean").write_text(
            "import ChemLean.Statements\nimport AssaySubmission\n"
            f"theorem assay_proved : _root_.ChemLean.{statement} := _root_.Assay.solution\n"
            f"theorem assay_disproved : ¬ _root_.ChemLean.{statement} := _root_.Assay.solution\n"
            "#print axioms assay_proved\n#print axioms assay_disproved\n", encoding="utf-8", newline="\n")
        r = run_lean(tmp / "AssayCheck.lean", extra_path=tmp)
        out = r.stdout + r.stderr
    error_lines = {int(x) for x in re.findall(r"AssayCheck\.lean:(\d+):\d+: error", out)}
    if error_lines - {3, 4} or (r.returncode != 0 and not error_lines):
        return {"verdict": "invalid", "reason": "check file failed", "lean_output": out[-2000:]}
    ok = [v for line, v in [(3, "proved"), (4, "disproved")] if line not in error_lines]
    if len(ok) != 1:
        return {"verdict": "invalid", "reason": f"Assay.solution proves neither ChemLean.{statement} nor its negation",
                "lean_output": out[-2000:]}
    verdict = ok[0]
    name = f"assay_{verdict}"
    if f"'{name}' does not depend on any axioms" in out:
        axioms = set()
    else:
        m = re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]", out)
        if not m:
            return {"verdict": "invalid", "reason": "could not read the axiom report", "lean_output": out[-2000:]}
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = axioms - ALLOWED_AXIOMS
    if extra:
        return {"verdict": "invalid", "reason": f"uses disallowed axioms: {sorted(extra)}"}
    return {"verdict": verdict, "statement": f"ChemLean.{statement}", "axioms": sorted(axioms)}


# ---------- level 3: pinned xTB calculation ----------

# A method name pins the program version and every setting that changes the result.
# ponytail: pinned by version check + binary hash; run inside a container once Docker is available
METHODS = {
    "gfn2-xtb-6.8.0": {"version": "6.8.0", "args": ["--gfn", "2", "--opt", "normal"]},
}
XTB = Path(os.environ.get("ASSAY_XTB") or CONFIG.get("xtb")
           or Path(__file__).resolve().parent / "tools" / "xtb" / "stage" / "bin" / "xtb.exe")

ELEMENTS = {  # symbol: (atomic number, covalent radius in Angstrom, Cordero et al. 2008)
    "H": (1, 0.31), "B": (5, 0.84), "C": (6, 0.76), "N": (7, 0.71), "O": (8, 0.66), "F": (9, 0.57),
    "Si": (14, 1.11), "P": (15, 1.07), "S": (16, 1.05), "Cl": (17, 1.02), "Br": (35, 1.20),
}
BOND_FACTOR = 1.25  # atoms are bonded when closer than 1.25 x the sum of covalent radii

# property name: (regex on xTB output, unit)
XTB_PROPERTIES = {
    "homo_lumo_gap": (r"HOMO-LUMO GAP\s+(-?[\d.]+) eV", "eV"),
    "total_energy": (r"TOTAL ENERGY\s+(-?[\d.]+) Eh", "Eh"),
    "dipole": (r"molecular dipole:.*?full:\s+\S+\s+\S+\s+\S+\s+(-?[\d.]+)", "Debye"),
}


def bond_graph(symbols, coords):
    """Bonds as a set of index pairs, from covalent radii."""
    bonds = set()
    for i in range(len(coords)):
        for j in range(i + 1, len(coords)):
            cutoff = BOND_FACTOR * (ELEMENTS[symbols[i]][1] + ELEMENTS[symbols[j]][1])
            if math.dist(coords[i], coords[j]) < cutoff:
                bonds.add((i, j))
    return bonds


def is_connected(n, bonds):
    seen, stack = {0}, [0]
    adj = {i: [] for i in range(n)}
    for i, j in bonds:
        adj[i].append(j)
        adj[j].append(i)
    while stack:
        for k in adj[stack.pop()]:
            if k not in seen:
                seen.add(k)
                stack.append(k)
    return len(seen) == n


def check_xtb_property(params, submission_text):
    """Optimize the submitted molecule with a pinned xTB method and compare one property with the record.
    The molecule must keep its bonds during optimization, so the result belongs to the submitted structure."""
    method = METHODS[params["method"]]
    symbols, exact = read_xyz(submission_text)
    coords = [tuple(float(c) for c in a) for a in exact]
    charge = int(params.get("charge", "0"))
    allowed = set(params["elements"])
    if not 1 <= len(symbols) <= int(params["max_atoms"]):
        return {"verdict": "invalid", "reason": f"needs 1 to {params['max_atoms']} atoms, got {len(symbols)}"}
    if not set(symbols) <= allowed:
        return {"verdict": "invalid", "reason": f"elements outside {sorted(allowed)}: {sorted(set(symbols) - allowed)}"}
    if any(math.dist(coords[i], coords[j]) < 0.5 for i in range(len(coords)) for j in range(i + 1, len(coords))):
        return {"verdict": "invalid", "reason": "two atoms closer than 0.5 Angstrom"}
    if (sum(ELEMENTS[s][0] for s in symbols) - charge) % 2:
        return {"verdict": "invalid", "reason": "odd electron count; problems are closed-shell (uhf 0)"}
    bonds = bond_graph(symbols, coords)
    if not is_connected(len(symbols), bonds):
        return {"verdict": "invalid", "reason": "submission is not a single connected molecule"}

    version = subprocess.run([str(XTB), "--version"], capture_output=True, text=True, encoding="utf-8",
                             errors="replace").stdout
    if f"xtb version {method['version']} " not in version:
        return {"verdict": "error", "reason": f"{XTB} is not xtb {method['version']}; refusing to run a different version"}
    env = {**os.environ, "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1", "MKL_NUM_THREADS": "1"}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "submission.xyz").write_text(submission_text.replace("\r\n", "\n"), encoding="utf-8", newline="\n")
        r = subprocess.run([str(XTB), "submission.xyz", *method["args"], "--chrg", str(charge), "--uhf", "0"],
                           cwd=tmp, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=int(params.get("timeout_s", "600")))
        out = r.stdout + r.stderr
        if r.returncode != 0 or "normal termination of xtb" not in out:
            return {"verdict": "invalid", "reason": "xtb did not terminate normally", "xtb_output": out[-1500:]}
        if "GEOMETRY OPTIMIZATION CONVERGED" not in out:
            return {"verdict": "invalid", "reason": "geometry optimization did not converge"}
        opt_symbols, opt_exact = read_xyz((tmp / "xtbopt.xyz").read_text(encoding="utf-8"))
    if bond_graph(opt_symbols, [tuple(float(c) for c in a) for a in opt_exact]) != bonds:
        return {"verdict": "invalid", "reason": "bonds changed during optimization; submit a structure that is a minimum"}
    pattern, unit = XTB_PROPERTIES[params["property"]]
    m = re.search(pattern, out, re.S)
    if not m:
        return {"verdict": "error", "reason": f"could not find {params['property']} in xtb output"}
    value = float(m.group(1))
    return {"verdict": record_verdict(value, float(params["record"]), float(params["tolerance"]), params["goal"]),
            params["property"]: value, "unit": unit, "record": params["record"], "method": params["method"],
            "xtb_sha256": hashlib.sha256(XTB.read_bytes()).hexdigest()}


CHECKERS = {"lj_energy": check_lj_energy, "lean_proof": check_lean_proof, "xtb_property": check_xtb_property}


# ---------- CLI ----------

def check(problem_path, submission_path):
    problem_bytes = Path(problem_path).read_bytes()
    submission_bytes = Path(submission_path).read_bytes()
    problem = json.loads(problem_bytes)
    try:
        result = CHECKERS[problem["checker"]](problem["params"], submission_bytes.decode("utf-8"))
    except (ValueError, IndexError, ZeroDivisionError, subprocess.TimeoutExpired) as e:
        result = {"verdict": "invalid", "reason": str(e)}
    log = {
        "problem": problem["id"], "level": problem["level"], **result,
        "problem_sha256": hashlib.sha256(problem_bytes).hexdigest(),
        "submission_sha256": hashlib.sha256(submission_bytes).hexdigest(),
        "submission": str(submission_path),
        "checked_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    # ponytail: unsigned log; add signatures once results come from people you don't control
    with open(Path(__file__).with_name("results.jsonl"), "a", encoding="utf-8") as f:
        f.write(json.dumps(log) + "\n")
    return log


def selftest():
    # two atoms at distance 1: E = 4(1 - 1) = 0 exactly
    lo, hi = lj_energy_bounds([(0, 0, 0), (1, 0, 0)])
    assert lo <= 0 <= hi and hi - lo <= Fraction(1, 2 ** 100)
    # two atoms at r^2 = 2^(1/3) is the minimum E = -1; at r = 1.12246 (rational, close to it) E is just above -1
    lo, hi = lj_energy_bounds([(0, 0, 0), (Fraction("1.12246"), 0, 0)])
    assert -1 < lo < -0.99999999
    # right triangle with legs 2 (r^2 = 4, 4, 8): exact energy known in closed form
    exact = 2 * 4 * (Fraction(1, 4 ** 6) - Fraction(1, 4 ** 3)) + 4 * (Fraction(1, 8 ** 6) - Fraction(1, 8 ** 3))
    lo, hi = lj_energy_bounds([(0, 0, 0), (2, 0, 0), (0, 2, 0)])
    assert lo <= exact <= hi and hi - lo <= Fraction(3, 2 ** PREC)
    # coincident atoms are rejected
    try:
        lj_energy_bounds([(0, 0, 0), (0, 0, 0)])
        raise AssertionError("coincident atoms accepted")
    except ValueError:
        pass
    # verdicts
    p = {"n": "2", "record": "-1.000000", "tolerance": "0.000001"}
    assert check_lj_energy(p, "2\n\nAr 0 0 0\nAr 1.122462 0 0")["verdict"] == "matches_record"
    assert check_lj_energy(p, "2\n\nAr 0 0 0\nAr 1.5 0 0")["verdict"] == "worse_than_record"
    assert check_lj_energy({**p, "record": "-0.9"}, "2\n\nAr 0 0 0\nAr 1.122462 0 0")["verdict"] == "new_record"
    assert check_lj_energy({**p, "n": "3"}, "2\n\nAr 0 0 0\nAr 1 0 0")["verdict"] == "invalid"
    assert record_verdict(2.0, 2.5, 0.01, "min") == "new_record"
    assert record_verdict(2.505, 2.5, 0.01, "min") == "matches_record"
    assert record_verdict(3.0, 2.5, 0.01, "max") == "new_record"
    assert record_verdict(2.0, 2.5, 0.01, "max") == "worse_than_record"
    # bond graph: H2 at 0.74 A is bonded, two H atoms 3 A apart are not
    assert bond_graph(["H", "H"], [(0, 0, 0), (0.74, 0, 0)]) == {(0, 1)}
    assert not is_connected(2, bond_graph(["H", "H"], [(0, 0, 0), (3, 0, 0)]))
    print("selftest ok")


if __name__ == "__main__":
    if sys.argv[1:2] == ["selftest"]:
        selftest()
    elif sys.argv[1:2] == ["build-chemlean"]:
        build_chemlean()
    elif sys.argv[1:2] == ["check"] and len(sys.argv) == 4:
        print(json.dumps(check(sys.argv[2], sys.argv[3]), indent=2))
    else:
        print(__doc__)
        sys.exit(2)
