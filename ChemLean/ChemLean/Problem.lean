import Lean

/-!
# Assay commands inside Lean

* `assay_problem X status "open" refs "arXiv:…" := P` defines `X : Prop := P` and records its status
  (`open`, `solved` or `test`) and references. `#assay_problems` lists every problem in scope.
* `#assay_check X with h` reports whether the theorem `h` proves `X`, disproves it (proves `¬ X`) or
  neither, and which axioms it uses: the verdict `assay.py check` gives, shown while the proof is written.

The verdict that counts still comes from `assay.py check`, which compiles a submission in a fresh process,
so nothing the submission declares can change how the statement is read.
-/

namespace ChemLean

open Lean Elab Command

/-- A problem declared with `assay_problem`. -/
structure ProblemInfo where
  name : Name
  status : String
  refs : String
  deriving Inhabited

initialize problemExt : SimplePersistentEnvExtension ProblemInfo (Array ProblemInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- The axioms of ordinary classical mathematics; anything else (`sorryAx`, `Lean.ofReduceBool`) is refused. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def problemStatuses : List String := ["open", "solved", "test"]

syntax (name := assayProblem) (docComment)? "assay_problem " ident &"status" str &"refs" str
  " := " term : command

elab_rules : command
  | `($[$doc?:docComment]? assay_problem $id:ident status $st:str refs $refs:str := $body:term) => do
    unless problemStatuses.contains st.getString do
      throwErrorAt st "status must be one of {problemStatuses}"
    elabCommand (← `($[$doc?:docComment]? def $id : Prop := $body))
    let name := (← getCurrNamespace) ++ id.getId
    modifyEnv (problemExt.addEntry · { name, status := st.getString, refs := refs.getString })

syntax (name := assayCheck) "#assay_check " ident " with " ident : command

elab_rules : command
  | `(#assay_check $p:ident with $h:ident) => liftTermElabM do
    let pName ← realizeGlobalConstNoOverloadWithInfo p
    unless (problemExt.getState (← getEnv)).any (·.name == pName) do
      throwErrorAt p "{pName} was not declared with assay_problem"
    let hName ← realizeGlobalConstNoOverloadWithInfo h
    let hType := (← getConstInfo hName).type
    let stmt := mkConst pName
    let verdict ←
      if ← Meta.isDefEq hType stmt then pure "proves"
      else if ← Meta.isDefEq hType (mkNot stmt) then pure "disproves"
      else throwErrorAt h "invalid: {hName} proves neither {pName} nor its negation"
    let axioms ← collectAxioms hName
    let bad := axioms.filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do
      throwErrorAt h "invalid: {hName} {verdict} {pName} only with disallowed axioms {bad}"
    logInfo m!"{hName} {verdict} {pName}. Axioms: {axioms}"

elab "#assay_problems" : command => do
  let ps := problemExt.getState (← getEnv)
  logInfo ("\n".intercalate (ps.toList.map fun p => s!"{p.name} [{p.status}] {p.refs}"))

end ChemLean
