import FormalRV.Descent.CtrlGadget
import FormalRV.Audit.Textbook.Semantic.Composition.ProgramRow
import FormalRV.Descent.CoherentPPM

/-!
# Removing the last control qubit of the `shor` program for the PPM emitter

`Circ.toQParamPPMAST` refuses exactly one node of `Shor.prog`: the controlled call
`for 0 ≤ j < m: ctrl j: @ shift(m): modMulMCP(bits, N, …) @ id()`. Every other node already
descends: the gadget calls as calls, the `@ shift(m)` window as a window, the loop as a loop, and
`qftInv`'s `ctrl base+s: Rz(base+i, i-s)` natively. This module removes that one control with
`Circ.elimCtrlG`, using the slot table `shSlots` and ancilla `shAnc`, and checks by `#guard` that
the emitter accepts the result `shProgCtrlFree` with the gadget calls and the loop still there.
`shGadgetsCtl` closes the gadget environment `shGadgetsV` under twinning (`ctlClose`), and the
guards check that every gadget the result calls is defined. `Parse` builds on these definitions.

## Guards

- Anti-vacuity: inlining every gadget and unrolling every loop would also make the emitter accept
  the program, so `shProgCtrlFree.hasCall = true` and `ctrlPPMReady` separate the two.
- `Circ.toQParamPPMAST` has no gadget environment in its signature and compiles a `.call` by name,
  so it accepts a dangling call to `!ctl!modMulMCP`; §2b's closure guards supply the missing
  obligation that every called gadget is defined, and check that the closure adds the twin the
  program names.
- §3: the source really is refused, and for a control.
- §4: a controlled Hadamard (`CtrlGadget.ctrlH`) reaches the emitter as a controlled phase and costs
  exactly two `T`; what survives is a controlled `Rz`, which the emitter compiles natively.

`shGadgetsV` is a second `prog_env` on `Shor.prog`, so this control does not depend on the semantic
proof in `Proof`. These checks are `#guard`s, not theorems.
-/

namespace FormalRV.Audit.Vanilla.CtrlDescend

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CtrlGadget
open FormalRV.QParamPPM
open FormalRV.QParamSpec.CorpusShorRow (shProgC)

/-! ## §1. The slot table.

**A slot is not `declared width + 1`.**  The `.prog`'s `[q: …]` bounds are conservative and do
not nest: `modMulInPlace[q: 4*bits + 3]` (`Shor.prog:124`) is placed at `@ shift(bits)` inside
`modMulMCP[q: 4*bits + 3]` (`:105, :107`), and `bits + (4*bits+3) > 4*bits+3`.  So each slot is
chosen against the band that gadget's own `assumes`/`ensures` actually names.

And the outer slot is `4*bits+5`, not `4*bits+3`.  At `4*bits+3` the inner copy address would be
`bits + (3*bits+3) = 4*bits+3` — the same wire — and the emitted instruction would be `CX q q`.
`Circ.applyNat`'s CX writes `f t := f t ⊕ f a`, so a self-CX clears its wire: the control would be
silently zeroed and the multiplier would simply never fire.  `CtrlGadget`'s guard `N3c` is that
trap, pinned. -/

private def bitsE : GExpr := .var "bits"

def shSlots : SlotTable
  | "modMulInPlace" =>
      ⟨.add (.mul (.lit 3) bitsE) (.lit 3), .add (.mul (.lit 3) bitsE) (.lit 4)⟩
  | _ =>
      ⟨.add (.mul (.lit 4) bitsE) (.lit 5), .add (.mul (.lit 4) bitsE) (.lit 6)⟩

/-- The outer scratch wire.  One wire, not a supply indexed by control-nesting depth: nested
control is refused outright (`CtrlGadget` §7), so there is only ever one layer to serve.  `Shor`
never nested a control in the first place — no `.prog` in the tree does. -/
def shAnc : GExpr := .add (.add (.var "m") (.mul (.lit 4) bitsE)) (.lit 7)

/-! ## §2. The deliverable. -/

/-- The `shor` program with its one refused control removed. -/
def shProgCtrlFree : Circ := (elimCtrlG shSlots shAnc shProgC).getD .skip

-- The pass accepts the frozen, parsed `Shor` program.
#guard (elimCtrlG shSlots shAnc shProgC).isSome = true

-- …and the emitter accepts what comes out.  Before this, `toQParamPPMAST shProgC` was
--   `none`, and `scripts/lean_checks/CompileAllProgs.lean` reported `Shor  LOWER  refused`.
#guard (Circ.toQParamPPMAST shProgCtrlFree).isSome = true

-- The anti-vacuity pair.  Inlining would also make the emitter accept it, and would be wrong.
#guard shProgCtrlFree.hasCall = true
#guard ctrlPPMReady shProgCtrlFree = true

/-! ## §2b. The twin closure

§2's `toQParamPPMAST` guard passes over a dangling call.  `Circ.toQParamPPMAST : Circ → Option
QParamPPMAST` has no gadget environment in its signature: it compiles a `.call` by name
pass-through and never looks the callee up.  So `elimCtrlG` rewriting the controlled call to
`!ctl!modMulMCP` satisfies it whether or not that twin exists.

The obligation this section adds is that every gadget the result calls is defined; `ctlClose`
supplies the definitions, and the guards below check that the closure builds and covers every
call. -/

/-! `Shor`'s gadget environment.  A second `prog_env` on the same file, deliberately:
`Proof.lean` binds one at `:77`, but importing 8 000 lines of semantic proof to reach a name would
put this control downstream of everything it is supposed to be independent of. -/
prog_env shGadgetsV from "FormalRV/Examples/Shor/Shor.prog"

/-- The gadget environment closed under twinning: everything `elimCtrlG` may name. -/
def shGadgetsCtl : GadgetEnv := (ctlClose shSlots shGadgetsV 64 ["modMulMCP"]).getD []

-- The closure exists.  `ctlClose` returns `none` on any failure, so `isSome` is the
--   whole claim: a partial environment is not a value it can produce.
#guard (ctlClose shSlots shGadgetsV 64 ["modMulMCP"]).isSome = true

-- **And every gadget the result calls is defined.**  This is the guard whose absence let
--   §2 be green over a program that called something nobody had built.
#guard ((calledNames shProgCtrlFree).filter
          (fun n => (GadgetEnv.find shGadgetsCtl n).isNone &&
          (GadgetEnv.find shGadgetsV n).isNone)) = []

-- Anti-vacuity: the closure really did add something — it is strictly larger than the source
--   environment, and it contains the twin the program names.
#guard shGadgetsCtl.length > shGadgetsV.length
#guard (GadgetEnv.find shGadgetsCtl (ctlName "modMulMCP")).isSome = true

-- And the filter is not vacuously empty: the program does name the twin.
#guard (calledNames shProgCtrlFree).contains (ctlName "modMulMCP") = true

/-! ## §3. The controls that were, and were not, removed. -/

-- The source really was refused — without this the two guards above could be about a program
--   that never had the problem.
#guard (Circ.toQParamPPMAST shProgC).isNone = true
-- …and the reason was a control, not something else.
#guard ctrlPPMReady shProgC = false


/-! ## §4. Controlled Hadamard reaches the emitter, and costs two `T`.

`CtrlGadget` §6 validates `ctrlH` against the 2×2 matrices — that `U·U† = I` and `U·Z·U† = H`.
These two guards close the loop at the layer that consumes it, and they live here because
`CtrlGadget` is a `Circ`-level pass that must not import the PPM compiler. -/

-- The emitter takes a controlled Hadamard, because it has become a controlled phase.
#guard (Circ.toQParamPPMAST (FormalRV.Descent.CtrlGadget.ctrlH (.lit 0) (.lit 1))).isSome = true

-- And it costs exactly two `T` — one per `Ry`, no ancilla and no Toffoli.  A decomposition
--   that reached for the CCX ladder instead would show up here as a much larger number.
#guard ((circCensus (FormalRV.Descent.CtrlGadget.ctrlH (.lit 0) (.lit 1))).map
          (fun c => c.tCount - c.deepRots)) == some 2

-- The control is not eliminated, it is reduced: what survives is a controlled `Rz`, which the
--   emitter compiles natively as three Z-rotations.
#guard (match FormalRV.Descent.CtrlGadget.ctrlH (.lit 0) (.lit 1) with
        | .seq (.seq _ (.ctrl _ (.Rz _ _))) _ => true | _ => false)

end FormalRV.Audit.Vanilla.CtrlDescend
