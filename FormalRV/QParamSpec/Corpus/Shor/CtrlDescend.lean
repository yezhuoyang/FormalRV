/-
  THE `shor` PROGRAM'S LAST CONTROL QUBIT, REMOVED — AND THE EMITTER TAKES THE RESULT.

  `Circ.toQParamPPMAST` refuses exactly ONE node in the whole of `50_Shor.prog`:

      for 0 ≤ j < m:
        ctrl j:
          @ shift(m):
            modMulMCP(bits, N, …) @ id()          -- 50_Shor.prog:67-69

  Every other node already descends — the four gadget calls as calls, the `@ shift(m)` window as a
  window, the loop as a loop, and `qftInv`'s own `ctrl base+s: Rz(base+i, i-s)` (`:361-365`)
  NATIVELY, as `cpRungSym`.

  This file is the deliverable: `Circ.elimCtrlG` removes that one control, and the emitter accepts
  what comes out — with the gadget calls and the loop STILL THERE.

  ⚠⚠ THE ANTI-VACUITY GUARD IS THE POINT.  There is a route to this same place that has shipped
  for months: `ShorCapstone.lean:158-166` runs `expand 22 → pushEmbed → elimCtrl → toGate?`, which
  inlines every gadget and unrolls every loop.  A pass that had quietly done the same would satisfy
  "the emitter accepts it" perfectly.  `hasCall = true` and the loop-shape guard are what separate
  the two.
-/
import FormalRV.Descent.CtrlGadget
import FormalRV.QParamSpec.Corpus.Shor.ProgramRow
import FormalRV.Descent.CoherentPPM

namespace FormalRV.QParamSpec.Corpus.Shor.CtrlDescend

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CtrlGadget
open FormalRV.QParamPPM
open FormalRV.QParamSpec.CorpusShorRow (shProgC)

/-! ## §1. THE SLOT TABLE.

⚠⚠ **A SLOT IS NOT `declared width + 1`.**  The `.prog`'s `[q: …]` bounds are conservative and do
NOT nest: `modMulInPlace[q: 4*bits + 3]` (`50_Shor.prog:124`) is placed at `@ shift(bits)` INSIDE
`modMulMCP[q: 4*bits + 3]` (`:105, :107`), and `bits + (4*bits+3) > 4*bits+3`.  So each slot is
chosen against the band that gadget's own `assumes`/`ensures` actually names.

⚠ AND THE OUTER SLOT IS `4*bits+5`, NOT `4*bits+3`.  At `4*bits+3` the inner copy address would be
`bits + (3*bits+3) = 4*bits+3` — the same wire — and the emitted instruction would be `CX q q`.
`Circ.applyNat`'s CX writes `f t := f t ⊕ f a`, so a self-CX CLEARS its wire: the control would be
silently zeroed and the multiplier would simply never fire.  `CtrlGadget`'s guard `N3c` is that
trap, pinned. -/

private def bitsE : GExpr := .var "bits"

def shSlots : SlotTable
  | "modMulInPlace" =>
      ⟨.add (.mul (.lit 3) bitsE) (.lit 3), .add (.mul (.lit 3) bitsE) (.lit 4)⟩
  | _ =>
      ⟨.add (.mul (.lit 4) bitsE) (.lit 5), .add (.mul (.lit 4) bitsE) (.lit 6)⟩

/-- The outer scratch supply.  ⚠ It must DECREASE with control-nesting depth: the body is
controlled first, so the inner layer already writes `sup (d+1)` and `sup d` must sit above it.
`50_Shor` has nesting depth 1, so only `sup 0` is ever used. -/
def shSup : Nat → GExpr :=
  fun d => .add (.add (.var "m") (.mul (.lit 4) bitsE)) (.lit (7 - d))

/-! ## §2. THE DELIVERABLE. -/

/-- The `shor` program with its one refused control removed. -/
def shProgCtrlFree : Circ := (elimCtrlG shSlots shSup 0 shProgC).getD .skip

-- ★★★★★ THE PASS ACCEPTS THE FROZEN, PARSED `50_Shor` PROGRAM.
#guard (elimCtrlG shSlots shSup 0 shProgC).isSome = true

-- ★★★★★ …AND THE EMITTER ACCEPTS WHAT COMES OUT.  Before this, `toQParamPPMAST shProgC` was
--   `none`, and `scripts/CompileAllProgs.lean` reported `50_Shor  LOWER  refused`.
#guard (Circ.toQParamPPMAST shProgCtrlFree).isSome = true

-- ⚠★ THE ANTI-VACUITY PAIR.  Inlining would also make the emitter accept it, and would be wrong.
#guard shProgCtrlFree.hasCall = true
#guard ctrlPPMReady shProgCtrlFree = true

/-! ## §3. THE CONTROLS THAT WERE, AND WERE NOT, REMOVED. -/

-- ⚠ THE SOURCE REALLY WAS REFUSED — without this the two guards above could be about a program
--   that never had the problem.
#guard (Circ.toQParamPPMAST shProgC).isNone = true
-- ★ …and the reason was a control, not something else.
#guard ctrlPPMReady shProgC = false


/-! ## §4. CONTROLLED HADAMARD REACHES THE EMITTER, AND COSTS TWO `T`.

`CtrlGadget` §6 validates `ctrlH` against the 2×2 matrices — that `U·U† = I` and `U·Z·U† = H`.
These two guards close the loop at the layer that consumes it, and they live here because
`CtrlGadget` is a `Circ`-level pass that must not import the PPM compiler. -/

-- ★ The emitter takes a controlled Hadamard, because it has become a controlled PHASE.
#guard (Circ.toQParamPPMAST (FormalRV.Descent.CtrlGadget.ctrlH (.lit 0) (.lit 1))).isSome = true

-- ⚠★ AND IT COSTS EXACTLY TWO `T` — one per `Ry`, no ancilla and no Toffoli.  A decomposition
--   that reached for the CCX ladder instead would show up here as a much larger number.
#guard ((circCensus (FormalRV.Descent.CtrlGadget.ctrlH (.lit 0) (.lit 1))).map
          (fun c => c.tCount - c.deepRots)) == some 2

-- ⚠ THE CONTROL IS NOT ELIMINATED, IT IS REDUCED: what survives is a controlled `Rz`, which the
--   emitter compiles natively as three Z-rotations.
#guard (match FormalRV.Descent.CtrlGadget.ctrlH (.lit 0) (.lit 1) with
        | .seq (.seq _ (.ctrl _ (.Rz _ _))) _ => true | _ => false)

end FormalRV.QParamSpec.Corpus.Shor.CtrlDescend
