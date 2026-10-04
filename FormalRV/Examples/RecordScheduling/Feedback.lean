import FormalRV.Examples.RecordScheduling.Channels
import FormalRV.QParamSpecSys.Instrument.RecordChannelComposition

/-! The producer, decoder and feedback frame export one composed local branch contract.
Its selected frame reads the newly produced bit, never the caller's previous value. -/

namespace FormalRV.Examples.RecordScheduling.Feedback

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpecSys
open FormalRV.QEC.Semantics.Instr FormalRV.PauliRotation
open RecordChannelSchedule RecordChannelPrimitives RecordChannelComposition Channels

private instance : NeZero Fast.raw.length := ⟨by decide +kernel⟩

noncomputable def contract (outcomes : Bool × Bool) :=
  compose (branch outcomes 2) (compose (branch outcomes 4) (branch outcomes 5))

theorem run_contract (outcomes : Bool × Bool) (state : State 2) :
    (contract outcomes).run state =
      (branch outcomes 5).run ((branch outcomes 4).run ((branch outcomes 2).run state)) := by
  rw [contract, compose_run, compose_run]

/-- The complete branch contract includes the updated record and conditional quantum action. -/
theorem reads_new_outcome (outcomes : Bool × Bool) (state : State 2) :
    (contract outcomes).run state =
      let measured := { state.write .c 0 outcomes.1 with
        quantum := krausApply [onWire 0 (projHalf Z1 outcomes.1)] state.quantum }
      if outcomes.1 then
        { measured with quantum := krausApply [onWire 0 X1] measured.quantum }
      else measured := by
  rw [run_contract]
  change (guarded (constant [onWire 0 X1]) (.c, 0) (by decide +kernel)).run
    ((constant [1]).run ((recorded [onWire 0 (projHalf Z1 outcomes.1)] (.c, 0)
      outcomes.1 (by decide +kernel)).run state)) = _
  rw [identity_run, recorded_run, guarded, conditional_run]
  simp only [RecordChannelSchedule.read, register, FormalRV.QParamPPM.Instrument.State.write,
    and_self, ↓reduceIte, constant, Contract.run, id_eq]
  rfl

#verify_clean contract
#verify_clean run_contract
#verify_clean reads_new_outcome

end FormalRV.Examples.RecordScheduling.Feedback
