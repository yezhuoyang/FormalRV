/-
  scripts/ProbeGE2021Slots.lean — ★★★★★ **THE RECORD BAND, MEASURED — WHAT `checkFile` STRUCTURALLY
  CANNOT SAY.**

  `checkFile`'s record clauses are strong about SHAPE and silent about SIZE.  `Err.recOriginsCollide`
  says so in its own docstring: it fires only on origins that are SYNTACTICALLY the same slot after
  `normE`, and "says nothing about siblings that merely OVERLAP or leave a GAP (`g(cb)` then
  `g2(cb+500)`)".  So a stride that is one slot too short passes every gate in the parser and still
  makes two multiplication trips write the same classical bits — which, since a record write is an
  XOR into a slot that starts at `0`, CANCELS them.

  `60_GE2021.prog` threads `cb` through five levels of multiplicity, and the strides are hand-written
  ℕ expressions spelled INLINE (a `define` may not appear in a program body, §9.3).  Nothing in the
  Lean tree checks that arithmetic.  This does, the only way it can be checked: ELABORATE the whole
  program at concrete parameters and look at the ground slot indices.

  A PASS means, at that parameter point:
    * the elaboration is COMPLETE — no `.call` survives, so no band is hidden behind an un-inlined
      gadget (a partial elaboration would under-count and look clean);
    * every record slot is written EXACTLY ONCE (no duplicates);
    * the slots are CONSECUTIVE with no gaps;
    * they start at the program's own base — its declared `q:` width, `dim` — as §9.6 requires;
    * and they come out ALREADY ASCENDING in TIME order, which is the first-come-first-serve rule
      itself rather than a consequence of sorting.

  ⚠ TWO POINTS, NOT ONE.  A single point cannot separate a correct stride from one that happens to
  agree at that width; the second point moves `numMults`, `numWinMul`, `W`, `wExp` and `pieceLen`
  together so a stride that dropped any factor would show.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.Shor.Program.GateLang
open Exercise.Parser
open FormalRV.QParamSpec.Core

namespace ProbeGE2021Slots

/-- Every record slot a GROUND circuit writes, in EXECUTION order.  ⚠ A `.forRange` contributes its
    body ONCE here — which is exactly right, because elaboration has already unrolled every loop;
    a `.forRange` surviving in the argument would mean the term is not ground. -/
partial def measSlots : Circ → List Nat
  | .measure _ c => [c.eval [] []]
  | .seq a b | .ite _ a b => measSlots a ++ measSlots b
  | .cif _ b | .ctrl _ b | .embed _ b => measSlots b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measSlots b
  | _ => []

/-- ⚠ THE COMPLETENESS GUARD.  A `.call` left standing after elaboration hides every slot beneath
    it, and the report would then be clean about a circuit that is not the program. -/
partial def hasCall : Circ → Bool
  | .call .. => true
  | .seq a b | .ite _ a b => hasCall a || hasCall b
  | .cif _ b | .ctrl _ b | .embed _ b => hasCall b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasCall b
  | _ => false

/-- `T`/`Tbar` are the classical lookup tables.  Their VALUES pick which branches of the compile-time
    `if`s fire, and therefore which Cliffords are emitted — but not which slots are written, because
    every `measure` in this file sits outside those `if`s.  Non-zero anyway: a table of zeros is the
    degenerate input that makes a lookup emit nothing. -/
def aenv : ArrEnv := [("T", fun i => 5 + i % 7), ("Tbar", fun i => 3 + i % 5)]

/-- One parameter point.  `expected` is computed BY HAND from the `.prog`'s own `define`s
    (`measLaChain + numMults*wExp + regWidth`) so that the probe compares two independent
    derivations rather than restating one. -/
structure Point where
  label    : String
  dim      : Nat
  env      : VarEnv
  expected : Nat

def run (f : ProgFile) (genv : GadgetEnv) (pt : Point) : IO Bool := do
  let g := FormalRV.QParam.elabAt genv aenv 400 pt.env f.prog
  let ss := measSlots g
  let sorted := ss.mergeSort (fun a b => a ≤ b)
  let dups := (sorted.zip (sorted.drop 1)).filter (fun p => p.1 == p.2)
  let gaps := (sorted.zip (sorted.drop 1)).filter (fun p => p.2 > p.1 + 1)
  let complete := !hasCall g
  let inTime := ss == sorted
  let ok := complete && dups.isEmpty && gaps.isEmpty && ss.length == pt.expected
            && sorted.head? == some pt.dim
            && sorted.getLast? == some (pt.dim + pt.expected - 1) && inTime
  IO.println s!"── {pt.label}"
  IO.println s!"     fully elaborated (no `.call` left) : {complete}"
  IO.println s!"     slots written                      : {ss.length}  (expected {pt.expected})"
  IO.println s!"     band                               : [{sorted.head?}, {sorted.getLast?}]  \
(expected [{pt.dim}, {pt.dim + pt.expected - 1}])"
  IO.println s!"     duplicates                         : {dups.length}"
  IO.println s!"     gaps                               : {gaps.length}"
  IO.println s!"     ascending in TIME order            : {inTime}"
  IO.println s!"     ⇒ {if ok then "✅ PASS" else "❌ FAIL"}"
  return ok

/-- `wExp = wMul = 1` (`w = 2`), `W = 1`, `bits = 2`, `gSep = 1`, `pieceLen = 1`, `numMults = 1`,
`numWinMul = 2`.

    `measQROM(2) = 3`; `measPPRelease(1) = 2^1 − 1 − 1 = 0` twice, so `measUnlookup(1,2) = 1`;
    `measLookupAdd = 4`.  `measLaChain = 2·1·2·4 = 16`, `numMults·wExp = 1`,
    `regWidth = 2·(2·1+1) = 6`.  Total `23`. -/
def small : Point :=
  { label    := "small   wExp=1 wMul=1 W=1 bits=2 gSep=1 pieceLen=1 numMults=1 numWinMul=2"
  , dim      := 200
  , env      :=
      [ ("dim", 200), ("bits", 2), ("cm", 1), ("N", 3), ("Ninv", 3)
      , ("pBase", 0), ("wBase", 6), ("accBase", 12), ("addBase", 14)
      , ("wExp", 1), ("wMul", 1), ("W", 1), ("w", 2), ("gSep", 1), ("pieceLen", 1)
      , ("addrZone", 20), ("expWire", 40), ("recBase", 42)
      , ("numMults", 1), ("numWin", 1), ("numWinMul", 2), ("tSize", 2)
      , ("ctrl", 44), ("cb", 0), ("nA", 1), ("ehM", 2), ("ehL", 0), ("ehD", 4) ]
  , expected := 23 }

/-- `wExp = 2, wMul = 1` (`w = 3`), `W = 2`, `bits = 3`, `gSep = 1`, `pieceLen = 2`, `numMults = 2`,
`numWinMul = 6` — every factor of the stride moved.

    `measQROM(3) = 7`; `measPPRelease(1) = 0`, `measPPRelease(2) = 4 − 2 − 1 = 1`, so
    `measUnlookup(2,3) = 3`; `measLookupAdd = 10`.  `measLaChain = 2·2·6·10 = 240`,
    `numMults·wExp = 4`, `regWidth = 3·(2·2+1) = 15`.  Total `259`. -/
def large : Point :=
  { label    := "large   wExp=2 wMul=1 W=2 bits=3 gSep=1 pieceLen=2 numMults=2 numWinMul=6"
  , dim      := 400
  , env      :=
      [ ("dim", 400), ("bits", 3), ("cm", 1), ("N", 3), ("Ninv", 3)
      , ("pBase", 0), ("wBase", 6), ("accBase", 12), ("addBase", 14)
      , ("wExp", 2), ("wMul", 1), ("W", 2), ("w", 3), ("gSep", 1), ("pieceLen", 2)
      , ("addrZone", 20), ("expWire", 100), ("recBase", 110)
      , ("numMults", 2), ("numWin", 1), ("numWinMul", 6), ("tSize", 4)
      , ("ctrl", 130), ("cb", 0), ("nA", 2), ("ehM", 2), ("ehL", 0), ("ehD", 4) ]
  , expected := 259 }

end ProbeGE2021Slots

def main : IO Unit := do
  IO.println "══ 60_GE2021.prog — the record band, ELABORATED and counted ══"
  let src ← SourceLoad.loadProg "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  match parseChecked src with
  | .error e => IO.println s!"  parseChecked REFUSED — {e}"
  | .ok f =>
      let genv : GadgetEnv := f.gadgets.map (fun d => ⟨d.name, d.params, d.body, ""⟩)
      let a ← ProbeGE2021Slots.run f genv ProbeGE2021Slots.small
      let b ← ProbeGE2021Slots.run f genv ProbeGE2021Slots.large
      IO.println ""
      IO.println s!"VERDICT: {if a && b then "✅ both points clean" else "❌ a point FAILED"}"
