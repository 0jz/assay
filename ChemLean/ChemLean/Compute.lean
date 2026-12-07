import ChemLean.Indices

/-!
# Computable distance, Wiener index, diameter and connectivity

Mathlib's `SimpleGraph.dist` is defined as an infimum over walks, so `decide` cannot evaluate it.
Here distance is computed by breadth-first expansion (`ball`), and each computable version is proved
equal to the Mathlib definition. A counterexample on a concrete graph can then be checked with
`decide +kernel` (kernel-checked, no extra axioms).

Kernel evaluation is slow and grows roughly like n^4.6. Measured on cycle graphs (one `decide +kernel`
check each): Wiener index 5.7 s at 7 vertices, 10 s at 8, 29 s at 10, 68 s at 12; diameter about the
same; connectivity 0.6 s to 4.4 s.
-/

namespace ChemLean

open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The vertices reachable from `u` in at most `k` steps. -/
def ball (u : Fin n) : ℕ → Finset (Fin n)
  | 0 => {u}
  | k + 1 => ball u k ∪ univ.filter (fun v => ∃ w ∈ ball u k, G.Adj w v)

/-- Graph distance by breadth-first expansion: the number of steps before `v` enters the ball around `u`.
`0` when `v` is unreachable, like `SimpleGraph.dist`. Equal to it by `dist_eq_cdist`. -/
def cdist (u v : Fin n) : ℕ :=
  if v ∈ ball G u n then ((range n).filter (fun k => v ∉ ball G u k)).card else 0

/-- Computable Wiener index. Equal to `wienerIndex` by `wienerIndex_eq_cwiener`. -/
def cwiener : ℕ :=
  (∑ u, ∑ v, cdist G u v) / 2

/-- Computable diameter. Equal to `SimpleGraph.diam` on connected graphs by `diam_eq_cdiam`. -/
def cdiam : ℕ :=
  univ.sup (fun p : Fin n × Fin n => cdist G p.1 p.2)

variable {G}

theorem ball_succ_subset (u : Fin n) (k : ℕ) : ball G u k ⊆ ball G u (k + 1) := by
  intro v hv
  simp only [ball, mem_union]
  exact Or.inl hv

theorem ball_mono (u : Fin n) {a b : ℕ} (h : a ≤ b) : ball G u a ⊆ ball G u b := by
  induction b, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ b _ ih => exact ih.trans (ball_succ_subset u b)

/-- Walking `p` from a vertex of the `j`-ball lands in the `(j + p.length)`-ball. -/
theorem walk_mem_ball (u : Fin n) {x v : Fin n} (p : G.Walk x v) (j : ℕ) (hx : x ∈ ball G u j) :
    v ∈ ball G u (j + p.length) := by
  induction p generalizing j with
  | nil => simpa using hx
  | cons h q ih =>
    rw [Walk.length_cons, show j + (q.length + 1) = j + 1 + q.length by omega]
    apply ih
    simp only [ball, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨_, hx, h⟩

theorem mem_ball_iff (u v : Fin n) (k : ℕ) : v ∈ ball G u k ↔ ∃ p : G.Walk u v, p.length ≤ k := by
  constructor
  · induction k generalizing v with
    | zero =>
      intro hv
      simp only [ball, mem_singleton] at hv
      subst hv
      exact ⟨.nil, le_refl _⟩
    | succ k ih =>
      intro hv
      simp only [ball, mem_union, mem_filter, mem_univ, true_and] at hv
      rcases hv with hv | ⟨w, hw, hwv⟩
      · obtain ⟨p, hp⟩ := ih v hv
        exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := ih w hw
        exact ⟨p.concat hwv, by rw [Walk.length_concat]; omega⟩
  · rintro ⟨p, hp⟩
    exact ball_mono u hp (by simpa using walk_mem_ball u p 0 (by simp [ball]))

theorem reachable_iff_mem_ball (u v : Fin n) : G.Reachable u v ↔ v ∈ ball G u n := by
  rw [mem_ball_iff]
  constructor
  · intro h
    obtain ⟨p, hp, -⟩ := h.exists_path_of_dist
    have := hp.length_lt
    simp only [Fintype.card_fin] at this
    exact ⟨p, by omega⟩
  · rintro ⟨p, -⟩
    exact ⟨p⟩

theorem dist_eq_cdist (u v : Fin n) : G.dist u v = cdist G u v := by
  unfold cdist
  split_ifs with h
  · have hr : G.Reachable u v := (reachable_iff_mem_ball u v).2 h
    have key : ∀ k, v ∉ ball G u k ↔ k < G.dist u v := by
      intro k
      rw [mem_ball_iff, not_iff_comm, not_lt]
      constructor
      · intro hk
        obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
        exact ⟨p, by omega⟩
      · rintro ⟨p, hp⟩
        exact (dist_le p).trans hp
    have hd : G.dist u v ≤ n := by
      obtain ⟨p, hp⟩ := (mem_ball_iff u v n).1 h
      exact (dist_le p).trans hp
    have hset : (range n).filter (fun k => v ∉ ball G u k) = range (G.dist u v) := by
      ext k
      simp only [mem_filter, mem_range, key]
      omega
    rw [hset, card_range]
  · rw [dist_eq_zero_of_not_reachable]
    rwa [reachable_iff_mem_ball]

theorem wienerIndex_eq_cwiener : wienerIndex G = cwiener G := by
  simp only [wienerIndex, cwiener, dist_eq_cdist]

theorem connected_iff_ball [NeZero n] : G.Connected ↔ ∀ u v, v ∈ ball G u n := by
  rw [SimpleGraph.connected_iff]
  simp only [SimpleGraph.Preconnected, reachable_iff_mem_ball]
  exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

theorem diam_eq_cdiam (h : G.Connected) : G.diam = cdiam G := by
  haveI : Nonempty (Fin n) := h.nonempty
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
    rw [← huv, dist_eq_cdist]
    exact le_sup (f := fun p : Fin n × Fin n => cdist G p.1 p.2) (mem_univ (u, v))
  · apply Finset.sup_le
    rintro ⟨u, v⟩ -
    rw [← dist_eq_cdist]
    exact dist_le_diam ((connected_iff_ediam_ne_top (G := G)).1 h)

end ChemLean
