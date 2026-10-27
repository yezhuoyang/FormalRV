import FormalRV.Compile.FileCertificate.CursorReachability
import FormalRV.Compile.Register.Cursor.CursorObservationFamily
import FormalRV.Compile.Execution.ExecutionObservation

/-!
# Branch weights and events under branch-dependent decoding

This module shows that branch-dependent decoding preserves each physical branch weight (`trace`) and every
event on the source-visible latest records (`events`), including joins with different active bindings.
-/

namespace FormalRV.Compile.CursorReplayProbability

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open AddressedPauliMatrix TranslationValidation

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {place : Placement}
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code) (initial : CReg → Nat → Bool)

theorem trace (state : GuardedObservation.State (Density width))
    (ready : CursorReachability.Available code dataCapacity sourceWidth inventory state.cursor)
    (valid : AddressedExecution.GlobalSpace code width place inventory state.physical.quantum) :
    Matrix.trace ((GuardedObservation.observe
      (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
        layout block) initial state).quantum) = Matrix.trace state.physical.quantum := by
  obtain ⟨cursor⟩ := ready.2
  exact CursorObservationFamily.trace cursor layout block state.physical.quantum valid

theorem events (outputs : List (GuardedObservation.State (Density width)))
    (ready : ∀ state ∈ outputs,
      CursorReachability.Available code dataCapacity sourceWidth inventory state.cursor)
    (valid : ∀ state ∈ outputs,
      AddressedExecution.GlobalSpace code width place inventory state.physical.quantum)
    (event : (CReg → Nat → Bool) → Bool) :
    ExecutionObservation.eventWeight event (outputs.map (GuardedObservation.observe
      (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
        layout block) initial)) =
      ExecutionObservation.eventWeight event (outputs.map (fun state ↦
        ExecutionSimulation.observe state.cursor.records initial state.physical)) := by
  unfold ExecutionObservation.eventWeight
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro state hs
  change (if event (GuardedObservation.observe
    (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
      layout block) initial state).records then Matrix.trace _ else 0) = _
  rw [trace layout block initial state (ready state hs) (valid state hs)]
  rfl

#verify_clean trace
#verify_clean events

end FormalRV.Compile.CursorReplayProbability
