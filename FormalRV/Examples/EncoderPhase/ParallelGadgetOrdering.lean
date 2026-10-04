import FormalRV.Compile.System.Physical.SystemNativeOrdering
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Automatic quantum ordering for all 26 actual operations expanded from two simultaneous
gadget calls. This adds no pairwise matrix computations to the local gadget proof obligations. -/
namespace FormalRV.Examples.EncoderPhase.ParallelGadgetOrdering

set_option autoImplicit false

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemPhysicalArena SystemInstrumentQuantum
open SystemInstrumentOutcomes

sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/parallel_calls.sysprog"

def space := ofTotals program.env totals
def arena : SystemEncoder.Block 6 := ⟨.anc, 0⟩
def placement := (certify space arena).get (by decide +kernel)

theorem checked : SystemNativeOrdering.audit placement program.env raw = true := by
  decide +kernel

theorem concrete_calls : raw.length = 26 ∧
    program.body = .seq (.call "preparePhase" [.lit 2, .lit 0] ⟨.lit 0, .ns⟩)
      (.call "preparePhase" [.lit 5, .lit 1] ⟨.lit 0, .ns⟩) := by decide +kernel

theorem ordered_quantum
    (calls : SystemInstrument.Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : DensityState (Fin (2 ^ space.width))) :
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf placement) calls program.env 0
      (Materialize.asProgram ops) state) =
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf placement) calls program.env 0
      (Materialize.asProgram raw) state) := by
  rw [selected]
  exact SystemNativeOrdering.scheduled placement schedule execution.orderPreserved checked
    calls 0 state

theorem resources : TextResourceAudit.ScheduledMatches certificate 8 3300 := by decide +kernel

#verify_clean checked
#verify_clean concrete_calls
#verify_clean ordered_quantum
#verify_clean resources

end FormalRV.Examples.EncoderPhase.ParallelGadgetOrdering
