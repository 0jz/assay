import ChemLean.Statements

/-! In-editor checks with `#assay_check` (see `ChemLean/ChemLean/Problem.lean`). Each failing check
below is an error on purpose: it shows the message a bad proof gets. -/

open ChemLean

#assay_problems

theorem k4 : ¬ AssayTestFalse := by
  intro h
  have hc : (⊤ : SimpleGraph (Fin 4)).Connected := by
    rw [connected_iff_ballMask]
    decide +kernel
  have hw := h ⊤ hc
  rw [wienerIndex_eq_fwiener] at hw
  revert hw
  decide +kernel

theorem tri : AssayTest := by
  unfold AssayTest firstZagreb; decide

theorem cheat : AssayTest := sorry
theorem off : 1 + 1 = 2 := rfl

#assay_check AssayTestFalse with k4
#assay_check AssayTest with tri
#assay_check AssayTest with cheat
#assay_check AssayTest with off
#assay_check SimpleGraph.Connected with tri
