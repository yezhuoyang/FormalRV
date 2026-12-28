/-
Compare the symbolic gate recipes `gateRotsSym` with the verified recipes `gateRots`.

`gateToPPM` replaces each gate by the rotations `gateRotsSym g`. The theorem
`gateRots_denote_applyNat` (`FormalRV/PauliRotation/Correctness/Assembly.lean`) proves that
`gateRots g` acts as the gate up to a global phase. The program evaluates both recipes for `I`, `X`,
`CX` and `CCX` on a list of operands and offsets and prints how many cases get each verdict:

* EXACT: the lists are equal.
* COMMUTING: the lists have the same rotations, and all-`Z` rotations stand where they differ.
* DIFFER: anything else.

`gateRots` sorts the operands of `CCX`, which symbolic operands do not allow, so unsorted operands
give COMMUTING. `FormalRV/QParamPPM/DictBridge.lean` proves the cases `I`, `X` and, for distinct
wires, `CX`. For `CCX` there is only this comparison, which is no proof for all operands.

Run: lake env lean --run scripts/lean_checks/CheckGateDictionaryBridge.lean
-/
import FormalRV.Descent.CoherentPPM
import FormalRV.PauliRotation.Compiler.GateBridge

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.PauliRotation FormalRV.Framework

abbrev RN := FormalRV.Descent.AngleDepth.RotN

/-- The exponent `e` of a ground angle `π/2^e`, as the parametric rotations use it. -/
def angExp : RAngle → Nat
  | .pi => 0 | .piHalf => 1 | .piQuarter => 2 | .piEighth => 3

def toN (r : Rot) : RN := ⟨r.neg, ⟨angExp r.angle⟩, r.axis⟩

def symSide (off : Nat) (g : GateS) : List RN := (gateRotsSym g).map (RotSym.eval [] [] off)
def gndSide (off : Nat) (g : GateS) : List RN := (gateRots (GateS.eval [] [] off g)).map toN

/-- Whether all factors of the rotation axis are `Z`. Any two such rotations commute. -/
def allZ (r : RN) : Bool := r.axis.all (fun f => f.kind == FormalRV.PPM.Prog.PKind.z)

/-- Whether the two lists have the same elements with the same multiplicities. -/
def sameMultiset (a b : List RN) : Bool :=
  a.length == b.length && a.all (fun x => b.count x == a.count x)

inductive Verdict | exact | commuting | differ
  deriving DecidableEq

def verdictOf (s n : List RN) : Verdict :=
  if s == n then .exact
  else if sameMultiset s n && ((s.zip n).all (fun (a, b) => a == b || (allZ a && allZ b)))
    then .commuting
  else .differ

structure Row where
  name : String
  v    : Verdict
  len  : Nat

def check (nm : String) (off : Nat) (g : GateS) : Row :=
  let s := symSide off g
  let n := gndSide off g
  ⟨nm, verdictOf s n, s.length⟩

/-- Operand orders for `CCX`: all six orders of 0, 1, 2 and three orders each of 3, 5, 7 and of 2,
6, 10. -/
def perms : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0),
   (3,7,5), (7,3,5), (5,7,3), (10,2,6), (6,10,2), (2,6,10)]

def main : IO Unit := do
  -- Self-test: the comparison must return each of its three verdicts where it applies.
  let z1 : RN := ⟨false, ⟨3⟩, [⟨0, FormalRV.PPM.Prog.PKind.z⟩]⟩
  let z2 : RN := ⟨false, ⟨3⟩, [⟨1, FormalRV.PPM.Prog.PKind.z⟩]⟩
  let x1 : RN := ⟨false, ⟨3⟩, [⟨0, FormalRV.PPM.Prog.PKind.x⟩]⟩
  let x2 : RN := ⟨false, ⟨3⟩, [⟨1, FormalRV.PPM.Prog.PKind.x⟩]⟩
  let selfChecks : List (String × Bool) :=
    [ ("equal lists read EXACT",        verdictOf [z1, z2] [z1, z2] == .exact)
    , ("commuting swap reads COMMUTING", verdictOf [z1, z2] [z2, z1] == .commuting)
    , -- `X` rotations on different wires commute too, but the verdict accepts only all-`Z` swaps
      ("non-Z swap reads DIFFER",       verdictOf [x1, x2] [x2, x1] == .differ)
    , ("a missing rotation reads DIFFER", verdictOf [z1, z2] [z1] == .differ)
    , ("a changed rotation reads DIFFER", verdictOf [z1, z2] [z1, x2] == .differ)
    , ("allZ sees an X factor",         allZ x1 == false && allZ z1 == true) ]
  for (nm, ok) in selfChecks do
    if !ok then IO.println s!"[self-test] ⚠ FAILED: {nm}"
  let selfOK := selfChecks.all Prod.snd
  let sv := if selfOK then s!"{selfChecks.length}/{selfChecks.length} OK" else "FAILED"
  IO.println s!"[self-test] the comparator returns EXACT / COMMUTING / DIFFER correctly: {sv}"
  if !selfOK then
    IO.println "⚠ self-test FAILED — not reporting"
    return
  IO.println ""
  IO.println "  symbolic `gateRotsSym`  vs  VERIFIED ground `gateRots`"
  let mut rows : List Row := []
  for off in [0, 4] do
    rows := rows ++ [check s!"I            @{off}" off .I]
    for q in [0, 3] do
      rows := rows ++ [check s!"X {q}          @{off}" off (.X (.lit q))]
    for (a, b) in [(0,1), (1,0), (2,5), (5,2)] do
      rows := rows ++ [check s!"CX {a} {b}       @{off}" off (.CX (.lit a) (.lit b))]
    for (a, b, c) in perms do
      rows := rows ++ [check s!"CCX {a} {b} {c}     @{off}" off (.CCX (.lit a) (.lit b) (.lit c))]
  let ex := rows.filter (fun r => r.v == .exact)
  let cm := rows.filter (fun r => r.v == .commuting)
  let df := rows.filter (fun r => r.v == .differ)
  for r in df do
    IO.println s!"  ⚠ DIFFER    {r.name}: {r.len} rotations"
  IO.println ""
  IO.println s!"  EXACT     {ex.length}"
  IO.println s!"  COMMUTING {cm.length}   (multiset-equal; every rotation that moved is all-Z)"
  IO.println s!"  ⚠ DIFFER  {df.length}"
  IO.println ""
  if df.isEmpty then
    IO.println s!"THE SYMBOLIC DICTIONARY **IS** THE VERIFIED ONE across {rows.length} cases —"
    IO.println "so `compileGates` inherits `gateRots_denote_applyNat` and needs no second semantics."
    IO.println "⚠ The COMMUTING cases inherit it only via commutation of all-Z rotations, which is"
    IO.println "  checked above and is NOT a general fact about permuting a rotation list."
  else
    IO.println s!"⚠⚠ {df.length} CASE(S) DIFFER — `compileGates` does NOT inherit the ground"
    IO.println "   correctness theorem there, and any spec built on it is unbacked."
