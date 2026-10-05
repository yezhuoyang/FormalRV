import FormalRV.Examples.CallMemory.SymbolicPrepare
import FormalRV.QParamSpecSys.Materialize.WitnessProofs
import Mathlib.Util.CountHeartbeats

/-! A single proof family supplies the actual preparation call's physical/protocol execution,
all declared service reservations and source expansion. The requested index changes both its
ancilla identity and start time. Caller composition and final VM admission remain separate.
-/
namespace FormalRV.Examples.CallMemory.ParametricProofSynthesis
open FormalRV.QParamSpecSys SymbolicPrepare Materialize

def StepProved (actual : Bindings) : Prop :=
  let i := envOf actual "i"
  (∃ step : ExecutionComposition.Certificate timing (fun _ ↦ 0) (body i)
    (memory i) (protocol i) 1,
    step.memoryAfter = memory (i + 1) ∧ step.protocolAfter = protocol (i + 1)) ∧
  Nonempty (GadgetServiceSpec.AuthoredGroup timing (fun _ ↦ 0)
    (VerifiedResources.factoryDemand []) specFields "prepare"
    (i * 1100) ((i + 1) * 1100) (body i)) ∧
  expand program.gadgets [("n", 100000)] 6 [("i", i)] [] (i * 1100)
    (.call "prepare" [.var "i"] ⟨.lit 0, .ns⟩) = some (body i)

def family : WitnessProofs.Family StepProved where
  Parameters := Nat
  bindings i := [("i", i)]
  recognize actual := actual.lookup "i"
  admitted i := decide (i < 100000)
  proved i _ := ⟨⟨callee (fun _ ↦ 0) i, rfl, rfl⟩, ⟨authored_group (fun _ ↦ 0) i⟩,
    by simpa only [gadgets_from_text] using trip_materialized 100000 i⟩

theorem every_admitted_index (i : Nat) (inside : i < 100000) :
    (family.synthesize [("i", i)]).isSome = true := by
  apply family.registered i
  · rfl
  · simpa [family] using inside

theorem actual_call_proved (i : Nat) (inside : i < 100000) : StepProved [("i", i)] := by
  apply family.sound
  simpa only [← family.synthesizes_iff] using every_admitted_index i inside

theorem malformed_bindings_refused :
    [[], [("j", 0)], [("i", 0), ("extra", 1)], [("i", 0), ("i", 1)],
      [("i", 100000)]].all (fun actual ↦ (family.synthesize actual).isNone) = true := by
  decide +kernel

/-- The caller composes only returned boundary states; neither gadget proof is reopened. -/
theorem adjacent_calls (i : Nat) (inside : i + 1 < 100000) :
    ∃ step : ExecutionComposition.Certificate timing (fun _ ↦ 0) (body i ++ body (i + 1))
      (memory i) (protocol i) 1,
      step.memoryAfter = memory (i + 2) ∧ step.protocolAfter = protocol (i + 2) := by
  obtain ⟨⟨first, hm, hp⟩, _⟩ := actual_call_proved i (by omega)
  obtain ⟨⟨second, sm, sp⟩, _⟩ := actual_call_proved (i + 1) inside
  rcases first with ⟨afterMemory, afterProtocol, ranMemory, ranProtocol, bound⟩
  dsimp at hm hp
  subst afterMemory
  subst afterProtocol
  let first : ExecutionComposition.Certificate timing (fun _ ↦ 0) (body i)
      (memory i) (protocol i) 1 :=
    ⟨memory (i + 1), protocol (i + 1), ranMemory, ranProtocol, bound⟩
  exact ⟨ExecutionComposition.sequential first second, sm, sp⟩

#count_heartbeats in
theorem first_index : StepProved [("i", 0)] := actual_call_proved 0 (by decide +kernel)

#count_heartbeats in
theorem last_index : StepProved [("i", 99999)] := actual_call_proved 99999 (by decide +kernel)

#verify_clean family
#verify_clean every_admitted_index
#verify_clean actual_call_proved
#verify_clean malformed_bindings_refused
#verify_clean adjacent_calls
#verify_clean first_index
#verify_clean last_index
end FormalRV.Examples.CallMemory.ParametricProofSynthesis
