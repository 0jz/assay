import ChemLean.Statements

namespace Assay

open ChemLean

/-- Counterexample: the complete graph K₄ is connected and has Wiener index 6 < 7. -/
theorem solution : ¬ ChemLean.AssayTestFalse := by
  intro h
  have hc : (⊤ : SimpleGraph (Fin 4)).Connected := by
    rw [connected_iff_ballMask]
    decide +kernel
  have hw := h ⊤ hc
  rw [wienerIndex_eq_fwiener] at hw
  revert hw
  decide +kernel

end Assay
