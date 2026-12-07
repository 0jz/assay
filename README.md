# Assay

A catalogue of precisely stated chemistry problems, and a checker that verifies submitted solutions.
The checker recomputes everything from the submitted object (proof, structure) and never trusts reported numbers.

| Level | What is checked | Checker | Example problems |
|---|---|---|---|
| 1 | A Lean proof of a ChemLean statement, or of its negation (a disproof) | `lean_proof` | DeLaViña–Waller, Randić vs radius, Linek, Brinkmann–Preissmann–Sasaki |
| 2 | A certified numeric bound (exact rational / interval arithmetic) | `lj_energy` | Lennard-Jones clusters LJ13, LJ38, LJ55 |
| 3 | A calculation with a pinned method and version | `xtb_property` | GFN2-xTB HOMO–LUMO gap and dipole benchmarks |

Plans for checking published (already solved) chemistry results, not only open problems: `ROADMAP.md`.

## Layout

- `assay/assay.py`: the checker (`check`, `selftest`, `build-chemlean`); the problem file format is documented at its top
- `assay/problems/`: one JSON file per problem
- `assay/examples/`: example submissions, including ones that must be rejected
- `ChemLean/`: Lean definitions of graph indices (`Indices.lean`), computable distance, Wiener index, diameter and
  connectivity (on bitmasks, fast enough for about 40 vertices) with proofs that they equal Mathlib's definitions (`Compute.lean`), and the open problems as `Prop`s
  (`Statements.lean`). A counterexample on a small concrete graph can be checked with `decide +kernel`; see
  `assay/examples/assay_test_false_disproof.lean`.
- `sources/`: scrapers for candidate problems (arXiv, ChemRxiv via Crossref, Stack Exchange) and a Claude classifier

## Setup

```
cp assay/config.example.json assay/config.json   # then edit the paths
python assay/assay.py selftest
```

- Level 1 needs Lean (elan). `ChemLean/` is a Lake package that requires Mathlib:
  ```
  cd ChemLean
  lake exe cache get   # prebuilt Mathlib, several GB
  lake build
  ```
  Then set `mathlib_project` in `assay/config.json` to the `ChemLean` folder (any built Lake project with Mathlib
  on the same toolchain also works) and run `python assay/assay.py build-chemlean`. Open the `ChemLean` folder
  in VS Code with the Lean 4 extension to get `#assay_check` verdicts in the editor.
  On Windows, clone the repository to a short path (such as `C:\src\assay`): Mathlib's files exceed the
  260-character path limit under deep folders.
- Level 3 needs xtb 6.8.0 (official build from https://github.com/grimme-lab/xtb/releases), at
  `assay/tools/xtb/stage/bin/xtb.exe` or the `xtb` path in `assay/config.json`. Any other version is refused.

## Inside Lean

ChemLean is a Lean library, and `ChemLean/ChemLean/Problem.lean` adds Assay's commands to Lean:

```lean
/-- Docstring with the statement's history. -/
assay_problem DeLaVinaWaller status "open" refs "arXiv:2605.24855" := ∀ d ..., ...

#assay_problems                         -- list problems, status and references
#assay_check DeLaVinaWaller with myProof  -- proves / disproves / invalid, with the axioms used
```

Molecules are written in SMILES and become ordinary Lean data (`ChemLean/ChemLean/Molecule.lean`):

```lean
#smiles "[O-][N+](=O)C"                       -- CH3NO2, charge 0, 4 atoms, 3 bonds, valence ok
example : (smiles% "C1=CC=CC=C1").valid = true := by decide
example : wienerIndex (smiles% "CCCC").graph = 10 := by rw [wienerIndex_eq_fwiener]; decide +kernel
```

`valid` checks that every atom is closed-shell and, in periods 1–2, within its octet. Aromatic SMILES are
converted to a Kekulé structure; aromatic N–H is written `[nH]`, as in RDKit. Demo: `assay/examples/molecule_demo.lean`.

`#assay_check` gives the same verdict as `assay.py check` while a proof is being written
(`assay/examples/assay_check_demo.lean`). The verdict that counts is still `assay.py check`'s, which compiles the
submission in a fresh process.

## Checking a submission

```
python assay/assay.py check assay/problems/lj13.json assay/examples/lj13_icosahedron.xyz
```

The verdict is printed and appended to `assay/results.jsonl` with SHA-256 hashes of the problem and the submission.

## License

Code and Lean files: MIT (see `LICENSE`). The scraped data keeps the licenses below.

## Data sources and licenses

`sources/problems.jsonl` and `sources/lean_candidates.jsonl` are scraped metadata; every record keeps its source URL.

- Stack Exchange questions (chemistry.stackexchange.com, mattermodeling.stackexchange.com): user contributions
  licensed under CC BY-SA 4.0; credit goes to the authors at each record's `url`.
- arXiv titles and abstracts: arXiv metadata, released under CC0.
- ChemRxiv records: metadata from the Crossref API; the linked preprints keep their own licenses.

## Known limits

- Level 1: kernel-check bypass is caught by a text match only (replay with `lean4checker` before accepting
  proofs from strangers). Counterexamples are evaluated by the Lean kernel with bitmask breadth-first search:
  a Wiener index took 10 s at 30 vertices and 35 s at 40 (cycles), 59 s for K₄₀; a diameter 28 s at 40.
  Past about 50 vertices, expect several minutes, and `set_option maxHeartbeats` may need raising. Each check also spends about a minute loading Mathlib.
- Level 3: the method is pinned by version and binary hash, not yet by a container image; tolerances are
  set by hand, not yet measured across machines.
- The level-3 problems are demo benchmarks, not open problems from the literature.
