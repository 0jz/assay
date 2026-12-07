import ChemLean.Indices

/-!
# Computable distance, Wiener index, diameter and connectivity

Mathlib's `SimpleGraph.dist` is defined as an infimum over walks, so `decide` cannot evaluate it.
Here distance is computed by breadth-first expansion (`ball`), and each computable version is proved
equal to the Mathlib definition. A counterexample on a concrete graph can then be checked with
`decide +kernel` (kernel-checked, no extra axioms).

Two versions: `ball`/`cdist` on `Finset`s (simple, slow: 68 s for a Wiener index at 12 vertices) and
`ballMask`/`fdist` on bitmasks (`|||` and `testBit` run on the kernel's built-in big-number arithmetic).
Use the bitmask lemmas `wienerIndex_eq_fwiener`, `diam_eq_fdiam`, `connected_iff_ballMask` for counterexamples.
Measured with `decide +kernel` (one check each): Wiener index of the cycle 5 s at 12 vertices, under 7 s at
20, 10 s at 30, 35 s at 40; of the complete graph K₄₀ 59 s; diameter of the 40-cycle 28 s.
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

/-! ## Bitmask breadth-first search

A vertex set is a natural number whose bit `v` is set when `v` is in the set. The kernel evaluates
`|||` and `testBit` on natural numbers with built-in big-number arithmetic, so this is much faster under
`decide +kernel` than `ball`, which unfolds `Finset` through lists and quotients. -/

theorem testBit_foldr_or {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℕ) (init i : ℕ)
    (l : List α) :
    (l.foldr (fun a acc => if p a then acc ||| f a else acc) init).testBit i = true ↔
      init.testBit i = true ∨ ∃ a ∈ l, p a ∧ (f a).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    split_ifs with h
    · rw [Nat.testBit_or, Bool.or_eq_true, ih]
      constructor
      · rintro ((h1 | ⟨b, hb, hpb, hfb⟩) | h2)
        · exact Or.inl h1
        · exact Or.inr ⟨b, Or.inr hb, hpb, hfb⟩
        · exact Or.inr ⟨a, Or.inl rfl, h, h2⟩
      · rintro (h1 | ⟨b, rfl | hb, hpb, hfb⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr hfb
        · exact Or.inl (Or.inr ⟨b, hb, hpb, hfb⟩)
    · rw [ih]
      constructor
      · rintro (h1 | ⟨b, hb, hpb, hfb⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨b, Or.inr hb, hpb, hfb⟩
      · rintro (h1 | ⟨b, rfl | hb, hpb, hfb⟩)
        · exact Or.inl h1
        · exact absurd hpb h
        · exact Or.inr ⟨b, hb, hpb, hfb⟩

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The neighbours of `w`, as a bitmask. -/
def nbrMask (w : Fin n) : ℕ :=
  (List.finRange n).foldr (fun v acc => if G.Adj w v then acc ||| 1 <<< v.val else acc) 0

/-- One breadth-first step: add the neighbours of every vertex in `b`. -/
def stepMask (b : ℕ) : ℕ :=
  (List.finRange n).foldr (fun w acc => if b.testBit w.val then acc ||| nbrMask G w else acc) b

/-- `ball G u k` as a bitmask (`testBit_ballMask`). -/
def ballMask (u : Fin n) : ℕ → ℕ
  | 0 => 1 <<< u.val
  | k + 1 => stepMask G (ballMask u k)

/-- Fast `cdist` (`fdist_eq_cdist`). -/
def fdist (u v : Fin n) : ℕ :=
  if (ballMask G u n).testBit v.val then
    ((range n).filter (fun k => (ballMask G u k).testBit v.val = false)).card
  else 0

/-- Fast `cwiener` (`wienerIndex_eq_fwiener`). -/
def fwiener : ℕ :=
  (∑ u, ∑ v, fdist G u v) / 2

/-- Fast `cdiam` (`diam_eq_fdiam`). -/
def fdiam : ℕ :=
  univ.sup (fun u => univ.sup (fun v => fdist G u v))

variable {G}

theorem testBit_nbrMask (w v : Fin n) : (nbrMask G w).testBit v.val = true ↔ G.Adj w v := by
  unfold nbrMask
  rw [testBit_foldr_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
    Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, Fin.val_inj]
  exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨v, h, rfl⟩⟩

theorem testBit_ballMask (u v : Fin n) (k : ℕ) :
    (ballMask G u k).testBit v.val = true ↔ v ∈ ball G u k := by
  induction k generalizing v with
  | zero => simp [ballMask, ball, Nat.one_shiftLeft, Nat.testBit_two_pow, Fin.val_inj, eq_comm]
  | succ k ih =>
    simp only [ballMask, stepMask, ball, mem_union, mem_filter, mem_univ, true_and]
    rw [testBit_foldr_or, ih]
    simp only [List.mem_finRange, true_and, ih, testBit_nbrMask]

theorem fdist_eq_cdist (u v : Fin n) : fdist G u v = cdist G u v := by
  simp only [fdist, cdist, testBit_ballMask, Bool.eq_false_iff, ne_eq, testBit_ballMask]

theorem wienerIndex_eq_fwiener : wienerIndex G = fwiener G := by
  simp only [wienerIndex_eq_cwiener, cwiener, fwiener, fdist_eq_cdist]

theorem diam_eq_fdiam (h : G.Connected) : G.diam = fdiam G := by
  rw [diam_eq_cdiam h, cdiam, fdiam, ← univ_product_univ, sup_product_left]
  simp only [fdist_eq_cdist]

theorem connected_iff_ballMask [NeZero n] :
    G.Connected ↔ ∀ u v : Fin n, (ballMask G u n).testBit v.val = true := by
  simp only [connected_iff_ball, testBit_ballMask]

end ChemLean
