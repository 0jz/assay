import ChemLean.Molecule
import ChemLean.Compute
open ChemLean

/-! Molecules from SMILES (see `ChemLean/ChemLean/Molecule.lean`). The last four `#smiles` lines are
errors on purpose: they show what malformed SMILES get. -/

#smiles "CCO"
#smiles "C1=CC=CC=C1"
#smiles "[NH4+].[Cl-]"
#smiles "OC(=O)C"
#smiles "FS(F)(F)(F)(F)F"
#smiles "C#N"
#smiles "[O-][N+](=O)C"
#smiles "C(C)(C)(C)(C)C"   -- five bonds to carbon: valence INVALID
#smiles "[CH3]"            -- methyl radical: valence INVALID
#smiles "c1ccc2ccccc2c1"      -- aromatic SMILES are converted to a Kekulé structure
#smiles "Cn1cnc2c1c(=O)n(C)c(=O)n2C" -- caffeine
#smiles "c1cc[nH]c1"         -- pyrrole: aromatic N-H is written [nH]
#smiles "c1ccnc1"            -- no Kekulé structure without [nH]
#smiles "C1CC"
#smiles "C(C"
#smiles "CC)"

example : (smiles% "CCO").count .C = 2 := by decide
example : (smiles% "Cn1cnc2c1c(=O)n(C)c(=O)n2C").formula = "C8H10N4O2" := by decide
example : (smiles% "C1=CC=CC=C1").valid = true := by decide
example : (smiles% "C(C)(C)(C)(C)C").valid = false := by decide
example : wienerIndex (smiles% "CCCC").graph = 10 := by
  rw [wienerIndex_eq_fwiener]; decide +kernel
#eval smiles% "C=O"
