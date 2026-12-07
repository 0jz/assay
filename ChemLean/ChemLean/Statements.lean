import ChemLean.Problem
import ChemLean.Indices
import ChemLean.Compute

/-!
# Open problems of chemical graph theory, stated as `Prop`s

Each problem is an `assay_problem` (a `def ... : Prop` plus its status and references, see
`ChemLean.Problem`), not a `theorem ... := sorry`, so a solution is any term of that type.
Assay checks a submission by elaborating `theorem assay_check : ChemLean.X := Assay.solution`
against these definitions and inspecting its axioms.

A disproof is a proof of `¬ ChemLean.X`. For a concrete counterexample graph, rewrite with the lemmas in
`ChemLean.Compute` (`wienerIndex_eq_fwiener`, `diam_eq_fdiam`, `connected_iff_ballMask`) and finish with
`decide +kernel`.
-/

namespace ChemLean

open SimpleGraph

/-- **DeLaViña–Waller conjecture** (2008). A connected graph with diameter `d > 2` on `2d + 1` vertices
has Wiener index at most that of the cycle `C_{2d+1}`.
Status: open. Proved for graphs with 0–3 or `n − 4` cut vertices (arXiv:2605.24855). -/
assay_problem DeLaVinaWaller status "open" refs "arXiv:2605.24855" :=
  ∀ (d : ℕ) (G : SimpleGraph (Fin (2 * d + 1))),
    G.Connected → 2 < d → G.diam = d → wienerIndex G ≤ wienerIndex (cycleGraph (2 * d + 1))

/-- **Randić index vs radius** (Fajtlowicz, Graffiti). A connected graph that is not a path on an even
number of vertices has Randić index at least its radius.
Status: open in general; proved for trees, unicyclic graphs and cacti (arXiv:2107.00071, 2309.11613). -/
assay_problem RandicRadius status "open" refs "arXiv:2107.00071, arXiv:2309.11613" :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → ¬ (Even n ∧ Nonempty (G ≃g pathGraph n)) →
      (G.radius.toNat : ℝ) ≤ randicIndex G

/-- **Merrifield–Simmons values of trees** (Linek). All but finitely many positive integers are the
number of independent sets of some tree.
Status: open (arXiv:2311.15334). -/
assay_problem LinekTrees status "open" refs "arXiv:2311.15334" :=
  ∃ N : ℕ, ∀ k ≥ N, ∃ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree ∧ merrifieldSimmons T = k

/-- **Brinkmann–Preissmann–Sasaki conjecture** (2015). Every cubic graph of girth at least 5 is Type 1:
it has a total colouring with 4 colours. Fullerenes are cubic of girth 5, so this covers them.
Status: open; proved for infinite families of fullerene nanodiscs (arXiv:2403.16310). -/
assay_problem BrinkmannPreissmannSasaki status "open" refs "arXiv:2403.16310" :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → 5 ≤ G.egirth → HasTotalColoring G 4

/-- Test problem for the Assay pipeline (not research): the triangle has `M₁ = 3 · 2² = 12`. -/
assay_problem AssayTest status "test" refs "" :=
  firstZagreb (⊤ : SimpleGraph (Fin 3)) = 12

/-- Test problem for disproofs (not research, and false): every connected graph on 4 vertices has
Wiener index at least 7. The complete graph `K₄` is a counterexample with Wiener index 6. -/
assay_problem AssayTestFalse status "test" refs "" :=
  ∀ G : SimpleGraph (Fin 4), G.Connected → 7 ≤ wienerIndex G

end ChemLean
