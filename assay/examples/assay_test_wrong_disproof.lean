import ChemLean.Statements

namespace Assay

/-- Not a valid disproof: AssayTest is true, so this "proof" has to use sorry. -/
theorem solution : ¬ ChemLean.AssayTest := by sorry

end Assay
