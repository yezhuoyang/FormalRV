import FormalRV.Examples.EncoderPhase.ParallelGadgetOrdering
import FormalRV.Compile.System.Physical.SystemNativeExpansion

/-! The simultaneous-call example now connects its actual structured executor to its
chronological quantum trace as well as the existing machine/resource certificate. -/
namespace FormalRV.Examples.EncoderPhase.StructuredParallelExecution

set_option autoImplicit false

open FormalRV.Compile FormalRV.QParamSpecSys ParallelGadgetOrdering
open SystemInstrumentQuantum SystemInstrumentOutcomes

theorem complete
    (calls : SystemInstrument.Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : DensityState (Fin (2 ^ space.width))) :
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf placement) calls program.env 0
      (Materialize.asProgram ops) state) =
      unordered (SystemInstrument.execute (SystemNativeInstrument.leaf placement)
        program.gadgets program.witness 4096 program.env 0 program.body state) ∧
    TextResourceAudit.ScheduledMatches certificate 8 3300 := by
  refine ⟨?_, resources⟩
  rw [selected]
  exact SystemNativeExpansion.scheduled placement program.env program.gadgets program.witness
    4096 4096 (by omega) program.body raw materialized checked schedule
    execution.orderPreserved calls state

#verify_clean complete

end FormalRV.Examples.EncoderPhase.StructuredParallelExecution
