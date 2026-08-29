/-
  scripts/CheckGateDictionaryBridge.lean
  ──────────────────────────────────────
  **IS THE SYMBOLIC GATE DICTIONARY THE *VERIFIED* ONE?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckGateDictionaryBridge.lean

  ## ★★ WHY THIS DECIDES WHETHER `compileGates` IS CORRECT

  `QParamPPMAST.compileGates` replaces each `gate` leaf by `gateRotsSym g`, and its docstring says those
  are *"the SYMBOLIC mirror of `PauliRotation/Compiler/GateDictionary.lean`, whose ground versions
  are verified"*.  The ground side really is verified — `PauliRotation/Correctness/Assembly.lean`

      gateRots_denote_applyNat : seqDenote n (gateRots g) = gphase g • applyMat n g

  proves the compiled rotation sequence denotes the gate's Boolean semantics, up to a global phase.

  ⇒ **If the symbolic dictionary INSTANTIATES to the ground one, `compileGates` is correct by
  transport and needs no second semantics.**  That is the whole question, and nothing had asked it:
  the only existing cross-checks are three `#guard`s on lengths and exponents in `Pins.lean`.

  ## ⚠ AND THE ANSWER IS "YES, UP TO A PERMUTATION" — WHICH IS WHY THIS SCRIPT REPORTS THREE VERDICTS

  `gateRots (.CCX a b t)` SORTS its operands (`sort3`); `cczRotsSym` cannot — `GExpr` indices are
  not comparable until an environment exists.  `CoherentPPM.lean` already anticipated this and
  claimed *"the seven-rotation SET is symmetric under permuting `a b c`, so the sort only picks a
  canonical printing order"*.  **That claim is now MEASURED rather than asserted**, and it is a
  claim about MULTISETS — the lists genuinely differ in ORDER whenever the operands are unsorted.

  ★ AND THE REORDER IS HARMLESS FOR A REASON THIS SCRIPT CHECKS: every rotation that moves has an
  ALL-`Z` axis, and all-`Z` Pauli rotations commute pairwise.  A permutation of commuting factors
  does not change the product, so `gateRots_denote_applyNat` transports regardless.  If a future
  edit ever makes a NON-`Z` rotation move, that argument silently stops being valid — so the
  condition is checked here, not trusted.

  Verdicts:
    EXACT       the two lists are equal, so the transport is immediate
    COMMUTING   equal as multisets, and every rotation that moved is all-`Z` ⇒ transport still holds
    ⚠ DIFFER    anything else — the transport argument does NOT hold and `compileGates` is unbacked
-/
import FormalRV.Descent.CoherentPPM
import FormalRV.PauliRotation.Compiler.GateBridge

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.Descent.CoherentPPM
open FormalRV.PauliRotation FormalRV.Framework

abbrev RN := FormalRV.Descent.AngleDepth.RotN

/-- The ground angle enum, as the depth the parametric layer uses.  ⚠ `RAngle` has exactly four
inhabitants and `RAngleN` is a `Nat`, so this direction is total and the other is not. -/
def angExp : RAngle → Nat
  | .pi => 0 | .piHalf => 1 | .piQuarter => 2 | .piEighth => 3

def toN (r : Rot) : RN := ⟨r.neg, ⟨angExp r.angle⟩, r.axis⟩

def symSide (off : Nat) (g : GateS) : List RN := (gateRotsSym g).map (RotSym.eval [] [] off)
def gndSide (off : Nat) (g : GateS) : List RN := (gateRots (GateS.eval [] [] off g)).map toN

/-- ★ An all-`Z` axis.  Two Pauli products commute when they share no anticommuting factor; two
all-`Z` products always do, which is the fact the COMMUTING verdict rests on. -/
def allZ (r : RN) : Bool := r.axis.all (fun f => f.kind == FormalRV.PPM.Prog.PKind.z)

/-- Multiset equality, by mutual containment plus equal length. -/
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

/-- Every ordering of three distinct wires, at several offsets — the CCX case is the only one where
the ground sort can bite, so it is swept rather than sampled. -/
def perms : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0),
   (3,7,5), (7,3,5), (5,7,3), (10,2,6), (6,10,2), (2,6,10)]

def main : IO Unit := do
  -- ★★ A CHECK THAT CANNOT FAIL IS NOT A CHECK.  The comparator is shown returning each of its
  --   three verdicts before any of them is believed — including `differ` on a dictionary that is
  --   deliberately wrong, which is the one that matters.
  let z1 : RN := ⟨false, ⟨3⟩, [⟨0, FormalRV.PPM.Prog.PKind.z⟩]⟩
  let z2 : RN := ⟨false, ⟨3⟩, [⟨1, FormalRV.PPM.Prog.PKind.z⟩]⟩
  let x1 : RN := ⟨false, ⟨3⟩, [⟨0, FormalRV.PPM.Prog.PKind.x⟩]⟩
  let x2 : RN := ⟨false, ⟨3⟩, [⟨1, FormalRV.PPM.Prog.PKind.x⟩]⟩
  let selfChecks : List (String × Bool) :=
    [ ("equal lists read EXACT",        verdictOf [z1, z2] [z1, z2] == .exact)
    , ("commuting swap reads COMMUTING", verdictOf [z1, z2] [z2, z1] == .commuting)
    , -- ⚠ THE LOAD-BEARING ONE: a swap of NON-commuting (X-type) rotations must NOT be excused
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
