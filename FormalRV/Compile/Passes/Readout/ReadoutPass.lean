import FormalRV.Compile.Passes.Select.SelectSound
import FormalRV.Core.Symbolic.Poly

/-!
# The optional pass `dead-port-read` on VQEC

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.10.  OCaml:
`compiler/lib/qppm_to_qec/rules/rules1.ml` (`dead_port_readout`), selected by
`--opt dead-port-read`.

The pass rewrites a measurement of one port factor, `measure [port e kind] -> dst`, into the leaf
`readout e kind dst` when the declared code reads that kind out transversally (`eligible`) and
the port was prepared earlier in the same loop trip.  This is R1's policy: a port prepared before
an enclosing loop is measured again by the next trip, so it is not read out.  A later use of a
port read out is not a reason to keep the measurement.  It makes the layout fail, as R1 refuses
it: `Lays.readout` puts a barrier on the port.

The rewrite changes no meaning.  A readout leaf means the measurement of its port factor, so the
pass is exact on the layout semantics at every call budget (`LayoutM.vevalL_readoutPass`).  What
differs is the layout: the destructive readout template, whose soundness is
`LayoutM.simK_readout`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Readout

open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM.Instrument (Step)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.QEC.Parametric (IdxExpr)

variable (eligible : PKind → Bool)

/-- One leaf, with the slots `L` prepared earlier in the trip: a measurement of a single port
factor of an eligible kind, at one of those slots, becomes a readout. -/
def readoutLeaf (L : List IdxExpr) : VLeaf → VLeaf
  | .measure ops dst =>
      match ops with
      | [.port e kind] =>
          if eligible kind && L.any (fun s ↦ decide (FormalRV.Core.Symbolic.norm s =
              FormalRV.Core.Symbolic.norm e)) then .readout e kind dst
          else .measure ops dst
      | _ => .measure ops dst
  | l => l

/-- The source slots a leaf prepares (`Local_plan.preparation`'s ports). -/
def leafPrepared : VLeaf → List IdxExpr
  | .prepare sp slot => (List.range (FormalRV.Compile.PreparationExecution.arity sp)).map
      fun i ↦ if i = 0 then slot else .add slot (.lit i)
  | _ => []

/-- The pass on a body, from the slots `L` prepared earlier in the trip; with the slots prepared
once it has run.  A loop body starts from none.  A port a branch arm or a guard prepares counts
too: a later use of it fails the layout either way.  Calls are unchanged (the callee's body is
rewritten with its gadget). -/
def readoutIn : List IdxExpr → VProg → VProg × List IdxExpr
  | L, .leaf l => (.leaf (readoutLeaf eligible L l), leafPrepared l ++ L)
  | L, .seq a b =>
      ((VProg.seq (readoutIn L a).1 (readoutIn (readoutIn L a).2 b).1),
        (readoutIn (readoutIn L a).2 b).2)
  | L, .forRange v lo hi b => (.forRange v lo hi (readoutIn [] b).1, L)
  | L, .forDown v hi b => (.forDown v hi (readoutIn [] b).1, L)
  | L, .ite p a b => (.ite p (readoutIn L a).1 (readoutIn L b).1,
      ((readoutIn L a).2.take ((readoutIn L a).2.length - L.length)) ++ (readoutIn L b).2)
  | L, .guard s b => (.guard s (readoutIn L b).1, (readoutIn L b).2)
  | L, p => (p, L)

/-- **The pass** on a body. -/
def readoutPass (p : VProg) : VProg := (readoutIn eligible [] p).1

def readoutGadget (g : VGadget) : VGadget := { g with body := readoutPass eligible g.body }

/-- The pass on a sequence of leaves, from the slots `L` prepared earlier. -/
def readoutLeaves : List IdxExpr → List VLeaf → List VLeaf
  | _, [] => []
  | L, l :: ls => readoutLeaf eligible L l :: readoutLeaves (leafPrepared l ++ L) ls

/-- The program a fused `CCX` is laid out as (`Select.toffV`), with its negative quarters'
ports read out destructively where the code reads their kind out: the pass on its leaves.  R1
and the OCaml chain (`compiler/lib/qppm_to_qec/lowering/lower_readout.ml`) read those quarters'
ports out as they read out any other port measured once in its trip. -/
def toffVR (a b t : FormalRV.QParamQEC.Syntax.LFactor) (pre : Option Quart) (x₁ : Quart)
    (us : List TUnit) (ns : List Quart) (x₂ : Quart) (post : Option Quart) : VProg :=
  leavesV (readoutLeaves eligible [] (toffVLeaves a b t pre x₁ us ns x₂ post))

end FormalRV.Compile.Passes.Readout
