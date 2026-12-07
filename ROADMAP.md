# Roadmap: checking chemistry that is already "solved"

Lean's biggest use in mathematics is not open problems but checking results that are already published:
the theorem is believed, the proof is in a paper, and no machine has checked it. Chemistry has the same kind
of backlog, and more of it: theorems in mathematical chemistry, counts and tables computed once by one program,
record energies reported to six decimals, and benchmark numbers that nobody recomputes.

This plan extends Assay from open problems to that backlog. Every claim gets the strongest check its kind allows,
and the level says how much to trust the result.

| Kind of claim | Example | Check | Trust |
|---|---|---|---|
| Theorem about a chemical model | Deficiency zero theorem; Wiener index of trees is largest for the path | Lean proof (level 1) | proved |
| Finite fact computed in a paper | Number of Kekulé structures of a benzenoid; alkane isomer counts | Lean `decide` or a certificate checked in Lean (level 1) | proved |
| Numeric record or bound | Best-known LJ₁₅₀ energy; Thomson problem energies | exact or interval evaluation by the checker (level 2) | proved for the model |
| Result of a calculation | xTB/DFT energy, barrier height, benchmark set | rerun with a pinned program and container (level 3) | reproduced, not proved |

## 1. Claim records

A claim is an `assay_problem` with status `solved` (a published result) plus:

- `source`: DOI or arXiv id and the theorem, table or figure number, so a reviewer can compare word for word;
- `check`: `unchecked`, `checked` (with the proof or result file), `disagrees` (the check contradicts the paper:
  the most valuable outcome), or `disputed` (the formal statement may not say what the paper says);
- `reviewed_by`: the person who compared the formal statement with the paper. A claim is not `checked` until a
  reviewer other than its author has signed off on the statement; a wrong statement is the main way a
  catalogue like this misleads.

Done when: `#assay_problems` and a generated page list claims by status, and `assay.py check` updates `check`.

## 2. Lean library (level 1)

Each module comes with its first checked claims, so the library grows from real use rather than in advance.

| Module | Contents | First claims to check |
|---|---|---|
| `Molecule` (done) | atoms, bonds, SMILES, valence, formula, graph | formulas and valence of standard molecules |
| `Reaction` | reactions as formula vectors, mass and charge balance, a `balance` tactic | balanced equations from textbooks; a reaction is balanceable iff its formula vectors are dependent over ℚ |
| `CRNT` | species, complexes, reactions, stoichiometric matrix, linkage classes, weak reversibility, deficiency; mass-action ODE | deficiency of textbook networks by `decide`; statement of the deficiency zero theorem, then its proof (large: needs a Lyapunov function argument) |
| `Benzenoid` | hexagonal systems, Kekulé structures as perfect matchings (the parser already finds one), Kekulé count, Clar number | Kekulé count of the linear acenes is n + 1; tables of Kekulé counts for small benzenoids |
| `Huckel` | Hückel matrix of a molecule's graph, orbital energies as eigenvalues (Mathlib `Matrix`) | spectrum of the cycle Cₙ is 2cos(2πk/n); the 4n + 2 rule for annulenes |
| `Enumeration` | trees as canonical forms, Pólya counting | alkane isomer counts (OEIS A000602) for n ≤ 12 by enumeration, then Otter's formula |
| `Fullerene` | cubic graphs with only 5- and 6-faces | a fullerene has exactly 12 pentagons (needs planar embeddings, which Mathlib does not have yet: the hardest item here) |
| `Indices` (started) | Wiener, Zagreb, Randić, Merrifield–Simmons | classical extremal results for trees (Entringer–Jackson–Snyder 1976, Gutman's surveys) |

Done when: each row's first claims are `checked`, with proofs in `ChemLean/Checked/`.

## 3. Certificates for big finite claims (level 1)

`decide` does not scale to "C₆₀ has 1812 isomers" or "this table of 5000 counts is right". For those:

- the claim ships with a certificate (a list of canonical forms, an explicit matching, a factorization);
- a small Lean checker, proved correct once, checks the certificate with `decide +kernel` on bitmask data,
  as `ballMask` does for distances (40-vertex graphs in under a minute);
- completeness ("no isomer is missing") is the hard part: it needs a proved canonical-form function, so start
  with claims where only soundness matters (each listed object is valid and they are pairwise distinct).

## 4. Certified numbers (level 2)

The checker computes the number from submitted data; it never runs submitted code.

- One `pair_potential` checker for Lennard-Jones, Morse (with parameter ρ) and Thomson (Coulomb on the sphere),
  with exact rational evaluation where the potential allows it and interval arithmetic for roots and exponentials.
- Load the Cambridge Cluster Database tables and certify every reported record (LJ up to 150 atoms,
  Morse, Thomson up to a few hundred charges). A record that does not reproduce is a `disagrees` result.
- Reaction networks: a multistationarity witness (rational rate constants and two steady states in one
  stoichiometric compatibility class) checked in exact arithmetic. Published claims that a network is
  multistationary become checkable.

## 5. Reproduced calculations (level 3)

- Guards before accepting a structure: Hessian with no imaginary frequency for a minimum (`xtb --ohess`), exactly
  one for a transition state; SCF convergence; ⟨S²⟩ for open-shell methods.
- PySCF next to xTB, both in a container image whose digest is written to `results.jsonl`, run with no network
  and fixed CPU, memory and time limits.
- Reproduce published benchmark numbers (a subset of GMTKN55, conformer energy sets) and mark each
  `checked` or `disagrees` with the tolerance used. Two independent programs that agree raise the trust of a
  level-3 result; they never make it a proof.

## 6. Trust boundary

Before accepting submissions from strangers or agents:

- replay every accepted Lean proof with `lean4checker` instead of the text match for `skipKernelTC`;
- run submissions in the container, not on the host;
- keep the checker small and reviewed: everything a verdict depends on is listed in `README.md`.

## 7. Sourcing claims

- Run `sources/classify.py` (needs an API key) with a new `kind`: published result vs open problem.
- Mine OEIS chemistry sequences (alkanes, benzenoids, Kekulé counts), the Cambridge Cluster Database,
  and survey papers in MATCH Commun. Math. Comput. Chem. for extremal results with explicit statements.
- Each new claim enters as `unchecked` with its source; formalization and review happen in the open.

## Order

1. Claim records and statuses (section 1), and `lean4checker` (section 6): small, and every later result depends on them.
2. `Reaction` and `CRNT` with the multistationarity witness checker: the largest body of checkable theorems.
3. `Benzenoid` and `Huckel`: they reuse the Kekulé matching and Mathlib's linear algebra.
4. The `pair_potential` checker and the Cambridge Cluster Database sweep: many claims at once, with a real chance
   of finding records that do not reproduce.
5. Hessian guard, PySCF and containers for level 3.
6. Certificates for large finite claims, then `Enumeration` and `Fullerene`.
