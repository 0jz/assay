import ChemLean.Indices

/-!
# Molecules and SMILES

A `Molecule` is a list of atoms (element, attached hydrogens, formal charge) and a list of bonds
(two atom indices and a bond order 1–3). Everything is computable, so properties of a concrete molecule
are proved with `decide`.

`smiles% "CCO"` is a `Molecule` written in SMILES; the parser runs while Lean elaborates, and the result is
an ordinary `Molecule` literal, so a statement about `smiles% "…"` is a statement about that literal.
`#smiles "CCO"` prints the formula, charge and valence check.

Supported SMILES: organic-subset atoms with implicit hydrogens, bracket atoms (`[NH4+]`, `[O-]`, `[Na+]`),
bonds `- = # :`, branches, ring closures (`1`–`9`, `%nn`), `.` between fragments, and aromatic atoms
(`c1ccccc1`, `c1cc[nH]c1`), which are converted to a Kekulé structure. As in RDKit, aromatic N, O, P and S get
no implicit hydrogens: pyrrole is `c1cc[nH]c1`. Stereo marks (`@`, `/`, `\`) and isotopes are accepted and
dropped.
-/

namespace ChemLean

inductive Element
  | H | Li | B | C | N | O | F | Na | Mg | Si | P | S | Cl | K | Ca | Br | I
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

namespace Element

def symbol : Element → String
  | H => "H" | Li => "Li" | B => "B" | C => "C" | N => "N" | O => "O" | F => "F" | Na => "Na"
  | Mg => "Mg" | Si => "Si" | P => "P" | S => "S" | Cl => "Cl" | K => "K" | Ca => "Ca" | Br => "Br"
  | I => "I"

/-- All elements, in alphabetical order of symbol. -/
def all : List Element := [B, Br, C, Ca, Cl, F, H, I, K, Li, Mg, N, Na, O, P, S, Si]

def ofSymbol? (s : String) : Option Element := all.find? (·.symbol == s)

def valenceElectrons : Element → ℕ
  | H => 1 | Li => 1 | B => 3 | C => 4 | N => 5 | O => 6 | F => 7 | Na => 1 | Mg => 2 | Si => 4
  | P => 5 | S => 6 | Cl => 7 | K => 1 | Ca => 2 | Br => 7 | I => 7

def period : Element → ℕ
  | H => 1 | Li | B | C | N | O | F => 2 | Na | Mg | Si | P | S | Cl => 3 | K | Ca | Br => 4 | I => 5

/-- Valences SMILES uses to add implicit hydrogens to organic-subset atoms. -/
def smilesValences : Element → List ℕ
  | B => [3] | C => [4] | N => [3, 5] | O => [2] | P => [3, 5] | S => [2, 4, 6]
  | F | Cl | Br | I => [1] | _ => []

end Element

structure Atom where
  elem : Element
  hydrogens : ℕ
  charge : ℤ
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

structure Bond where
  i : ℕ
  j : ℕ
  order : ℕ
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

structure Molecule where
  atoms : List Atom
  bonds : List Bond
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

namespace Molecule

variable (m : Molecule)

/-- Sum of the orders of the bonds at atom `i`. -/
def bondValence (i : ℕ) : ℕ :=
  (m.bonds.filter (fun b => b.i == i || b.j == i)).foldl (fun n b => n + b.order) 0

/-- Atom `i` is closed-shell: its non-bonding electrons are a non-negative even number, and in periods 1–2
it has at most an octet (a duet for hydrogen). Heavier atoms may be hypervalent (SF₆, ClO₄⁻). -/
def atomOk (i : ℕ) (a : Atom) : Bool :=
  let used : ℤ := m.bondValence i + a.hydrogens
  let lone : ℤ := a.elem.valenceElectrons - a.charge - used
  0 ≤ lone && lone % 2 == 0 && (3 ≤ a.elem.period || 2 * used + lone ≤ if a.elem == .H then 2 else 8)

/-- Bonds join two different existing atoms with order 1–3, no pair is bonded twice, and every atom
passes `atomOk`. -/
def valid : Bool :=
  let n := m.atoms.length
  m.bonds.all (fun b => b.i < n && b.j < n && b.i != b.j && 1 ≤ b.order && b.order ≤ 3) &&
  (m.bonds.mapIdx fun k b => (m.bonds.drop (k + 1)).all fun c =>
    !((b.i == c.i && b.j == c.j) || (b.i == c.j && b.j == c.i))).all id &&
  (m.atoms.mapIdx fun i a => m.atomOk i a).all id

/-- Number of atoms of element `e`, implicit hydrogens included. -/
def count (e : Element) : ℕ :=
  (m.atoms.map fun a => (if a.elem == e then 1 else 0) + (if e == .H then a.hydrogens else 0)).sum

def charge : ℤ := (m.atoms.map (·.charge)).sum

/-- Molecular formula in Hill order (C, H, then alphabetical; alphabetical when there is no carbon). -/
def formula : String :=
  let order := if m.count .C = 0 then Element.all
    else .C :: .H :: Element.all.filter (fun e => e != .C && e != .H)
  String.join (order.filterMap fun e =>
    let k := m.count e
    if k = 0 then none else some (e.symbol ++ if k = 1 then "" else toString k))

def bonded (i j : ℕ) : Bool :=
  m.bonds.any fun b => (b.i == i && b.j == j) || (b.i == j && b.j == i)

theorem bonded_comm (i j : ℕ) : m.bonded i j = m.bonded j i := by
  unfold bonded
  congr 1
  funext b
  exact Bool.or_comm _ _

/-- The molecular graph on the listed atoms (implicit hydrogens left out, as in chemical graph theory). -/
def graph : SimpleGraph (Fin m.atoms.length) where
  Adj u v := u ≠ v ∧ m.bonded u v = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [bonded_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel m.graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ m.bonded u v = true))

end Molecule

namespace Smiles

/-- Parser state. A bond of order `0` is aromatic until `kekulize` gives it order 1 or 2. -/
structure St where
  atoms : Array Atom := #[]
  organic : Array Bool := #[]
  arom : Array Bool := #[]
  bonds : Array Bond := #[]
  prev : Option ℕ := none
  stack : List ℕ := []
  bond : Option ℕ := none
  rings : List (ℕ × ℕ × Option ℕ) := []

def bondChar? : Char → Option ℕ
  | '-' => some 1 | '=' => some 2 | '#' => some 3 | ':' => some 0 | '/' => some 1 | '\\' => some 1
  | _ => none

def digitsVal (ds : List Char) : ℕ := ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

def St.bonded (st : St) (i j : ℕ) : Bool :=
  st.bonds.any fun b => (b.i == i && b.j == j) || (b.i == j && b.j == i)

/-- Order of a bond written without a symbol: aromatic between two aromatic atoms, else single. -/
def St.implicitOrder (st : St) (i j : ℕ) : ℕ :=
  if st.arom.getD i false && st.arom.getD j false then 0 else 1

def St.addAtom (st : St) (a : Atom) (org ar : Bool) : Except String St := do
  let idx := st.atoms.size
  let st' := { st with arom := st.arom.push ar }
  let bonds ← match st.prev, st.bond with
    | some p, b => pure (st.bonds.push ⟨p, idx, b.getD (st'.implicitOrder p idx)⟩)
    | none, none => pure st.bonds
    | none, some _ => throw "bond symbol with no atom before it"
  pure { st' with atoms := st.atoms.push a, organic := st.organic.push org, bonds,
                  prev := some idx, bond := none }

def St.ring (st : St) (d : ℕ) : Except String St := do
  let some p := st.prev | throw s!"ring closure {d} with no atom before it"
  match st.rings.find? (·.1 == d) with
  | some (_, q, o) =>
    let order ← match st.bond, o with
      | some x, some y => if x == y then pure x else throw s!"ring closure {d} has two bond orders"
      | x, y => pure ((x <|> y).getD (st.implicitOrder q p))
    if q == p || st.bonded q p then throw s!"ring closure {d} joins atoms that are already bonded"
    pure { st with bonds := st.bonds.push ⟨q, p, order⟩, rings := st.rings.filter (·.1 != d),
                   bond := none }
  | none => pure { st with rings := (d, p, st.bond) :: st.rings, bond := none }

def aromaticLetters : List Char := ['b', 'c', 'n', 'o', 'p', 's']

/-- A bracket atom, after the `[`: the atom, whether it is aromatic, and the rest of the input. -/
def bracket (cs : List Char) : Except String (Atom × Bool × List Char) := do
  let cs := cs.dropWhile Char.isDigit -- isotope, dropped
  let (sym, ar, cs) ← match cs with
    | a :: r =>
      if aromaticLetters.contains a then pure (String.singleton a.toUpper, true, r)
      else match r with
        | b :: r' =>
          if b.isLower && (Element.ofSymbol? (String.ofList [a, b])).isSome then
            pure (String.ofList [a, b], false, r')
          else pure (String.singleton a, false, r)
        | [] => pure (String.singleton a, false, r)
    | [] => throw "empty bracket atom"
  let some e := Element.ofSymbol? sym | throw s!"unknown element '{sym}'"
  let cs := cs.dropWhile (· == '@') -- chirality, dropped
  let (h, cs) := match cs with
    | 'H' :: r =>
      let ds := r.takeWhile Char.isDigit
      (if ds.isEmpty then 1 else digitsVal ds, r.dropWhile Char.isDigit)
    | _ => (0, cs)
  let (q, cs) : ℤ × List Char := match cs with
    | s :: r =>
      if s == '+' || s == '-' then
        let sign : ℤ := if s == '+' then 1 else -1
        let ds := r.takeWhile Char.isDigit
        if !ds.isEmpty then (sign * digitsVal ds, r.dropWhile Char.isDigit)
        else (sign * ((r.takeWhile (· == s)).length + 1), r.dropWhile (· == s))
      else (0, cs)
    | [] => (0, [])
  match cs with
  | ']' :: r => pure (⟨e, h, q⟩, ar, r)
  | _ => throw s!"bad bracket atom [{sym}…"

partial def go : List Char → St → Except String St
  | [], st => pure st
  | c :: cs, st => do
    if let some o := bondChar? c then
      if st.bond.isSome then throw "two bond symbols in a row"
      go cs { st with bond := some o }
    else if c == '(' then
      let some p := st.prev | throw "branch with no atom before it"
      go cs { st with stack := p :: st.stack }
    else if c == ')' then
      let p :: s := st.stack | throw "unmatched ')'"
      if st.bond.isSome then throw "bond symbol before ')'"
      go cs { st with prev := some p, stack := s }
    else if c == '.' then
      if st.bond.isSome then throw "bond symbol before '.'"
      go cs { st with prev := none }
    else if c.isDigit then
      go cs (← st.ring (c.toNat - '0'.toNat))
    else if c == '%' then
      let a :: b :: r := cs | throw "bad %nn ring number"
      if !(a.isDigit && b.isDigit) then throw "bad %nn ring number"
      go r (← st.ring (digitsVal [a, b]))
    else if c == '[' then
      let (a, ar, r) ← bracket cs
      go r (← st.addAtom a false ar)
    else if aromaticLetters.contains c then
      let some e := Element.ofSymbol? (String.singleton c.toUpper) | throw "unreachable"
      go cs (← st.addAtom ⟨e, 0, 0⟩ true true)
    else
      let (sym, r) := match c, cs with
        | 'C', 'l' :: r => ("Cl", r)
        | 'B', 'r' :: r => ("Br", r)
        | _, r => (String.singleton c, r)
      let some e := (if ["B", "C", "N", "O", "P", "S", "F", "Cl", "Br", "I"].contains sym
          then Element.ofSymbol? sym else none)
        | throw s!"unexpected character '{c}'"
      go r (← st.addAtom ⟨e, 0, 0⟩ true false)

/-- A perfect matching of `free` using `edges`, by backtracking from the vertex with the fewest options. -/
partial def perfectMatching (edges : List (ℕ × ℕ)) (free : List ℕ) : Option (List (ℕ × ℕ)) :=
  match free with
  | [] => some []
  | v0 :: _ =>
    let nbrs (v : ℕ) : List ℕ := edges.filterMap fun (a, b) =>
      if a == v && free.contains b then some b else if b == v && free.contains a then some a else none
    let v := (free.foldl (fun (best : ℕ × ℕ) x =>
      let k := (nbrs x).length; if k < best.2 then (x, k) else best) (v0, (nbrs v0).length)).1
    (nbrs v).findSome? fun w => ((perfectMatching edges ((free.erase v).erase w)).map ((v, w) :: ·))

def parse (s : String) : Except String Molecule := do
  let st ← go s.toList {}
  if !st.stack.isEmpty then throw "unmatched '('"
  if !st.rings.isEmpty then throw s!"unclosed ring {st.rings.map (·.1)}"
  if st.bond.isSome then throw "bond symbol at the end"
  if st.atoms.isEmpty then throw "no atoms"
  let bonds := st.bonds.toList
  -- bond valence with aromatic bonds counted as single
  let used (i : ℕ) : ℕ := (bonds.filter (fun b => b.i == i || b.j == i)).foldl
    (fun n b => n + max b.order 1) 0
  let atoms := (st.atoms.toList.zip (st.organic.toList.zip st.arom.toList)).mapIdx fun i (a, org, ar) =>
    if !org then a
    else if ar then
      -- aromatic C and B keep one valence for the double bond; aromatic N, O, P, S get no implicit H
      { a with hydrogens := if a.elem == .C || a.elem == .B
          then (a.elem.smilesValences.headD 0) - used i - 1 else 0 }
    else { a with hydrogens := ((a.elem.smilesValences.find? (used i ≤ ·)).map (· - used i)).getD 0 }
  -- aromatic atoms whose electron count is odd with single bonds only need one double bond
  let needs := (List.range atoms.length).filter fun i =>
    st.arom.getD i false &&
      let a := atoms.getD i default
      ((a.elem.valenceElectrons : ℤ) - a.charge - used i - a.hydrogens) % 2 != 0
  let edges := (bonds.filter fun b => b.order == 0 && needs.contains b.i && needs.contains b.j).map
    fun b => (b.i, b.j)
  let some mt := perfectMatching edges needs
    | throw "aromatic system has no Kekulé structure (check [nH] and ring sizes)"
  let inMatch (b : Bond) := mt.any fun (x, y) => (x == b.i && y == b.j) || (x == b.j && y == b.i)
  pure ⟨atoms, bonds.map fun b =>
    if b.order != 0 then b else { b with order := if inMatch b then 2 else 1 }⟩

end Smiles

open Lean Elab in
/-- `smiles% "CCO"`: the `Molecule` written in SMILES. -/
elab "smiles% " s:str : term => do
  match Smiles.parse s.getString with
  | .ok m => pure (toExpr m)
  | .error e => throwErrorAt s "SMILES: {e}"

open Lean Elab Command in
/-- `#smiles "CCO"` prints the formula, charge, size and valence check of a SMILES string. -/
elab "#smiles " s:str : command => do
  match Smiles.parse s.getString with
  | .ok m =>
    logInfo s!"{m.formula}, charge {m.charge}, {m.atoms.length} atoms, {m.bonds.length} bonds, \
      {if m.valid then "valence ok" else "valence INVALID"}"
  | .error e => throwErrorAt s "SMILES: {e}"

end ChemLean
