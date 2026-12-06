import Mathlib

/-!
# Topological indices of molecular graphs

Molecular graphs are Mathlib `SimpleGraph`s: atoms are vertices, bonds are edges
(hydrogen-suppressed, as usual in chemical graph theory).
-/

namespace ChemLean

open SimpleGraph Finset

variable {V : Type*} [Fintype V]

/-- Wiener index: the sum of distances over unordered pairs of vertices.
Summed over ordered pairs and halved; the ordered sum is even because `dist` is symmetric.
(`dist` is `0` between disconnected vertices, so only use this on connected graphs.) -/
noncomputable def wienerIndex (G : SimpleGraph V) : ℕ :=
  (∑ u, ∑ v, G.dist u v) / 2

/-- Merrifield–Simmons index: the number of independent vertex sets, the empty set included. -/
noncomputable def merrifieldSimmons (G : SimpleGraph V) : ℕ := by
  classical
  exact (univ.filter (fun s : Finset V => G.IsIndepSet (s : Set V))).card

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- First Zagreb index `M₁ = Σ_v deg(v)²`. -/
def firstZagreb : ℕ :=
  ∑ v, G.degree v ^ 2

/-- Second Zagreb index `M₂ = Σ_{uv ∈ E} deg(u)·deg(v)`. -/
def secondZagreb : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => G.degree u * G.degree v, fun _ _ => Nat.mul_comm _ _⟩ e

/-- Randić index `R = Σ_{uv ∈ E} 1/√(deg(u)·deg(v))`. -/
noncomputable def randicIndex : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v), fun _ _ => by dsimp only; rw [mul_comm]⟩ e

/-- A total colouring with `k` colours: vertices and edges are coloured so that adjacent vertices,
edges sharing an end, and an edge and either of its ends all get different colours. -/
def HasTotalColoring (k : ℕ) : Prop :=
  ∃ (cv : V → Fin k) (ce : G.edgeSet → Fin k),
    (∀ u v, G.Adj u v → cv u ≠ cv v) ∧
    (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
    (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ce e ≠ cv v)

end ChemLean
