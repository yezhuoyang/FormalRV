import FormalRV.Compile.FileCertificate.CursorReplayLocals
import FormalRV.Compile.FileCertificate.CursorReplayProbability

/-!
# File execution with branch-local observations and signed delivery

This module states file execution with generated branch-local quantum observations (`observation`) and ideal
signed delivery (`leaf`), in the theorem `correct`. Source bounds and the initial cursor are explicit
finite-stage obligations for the producer.
-/

namespace FormalRV.Compile.CursorFileExecution

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open AddressedPauliMatrix TranslationValidation

variable {source : SourceFile} {target : File} {environment : Environment}
  {width dataCapacity sourceWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}
  (c : DynamicFileStructure.Certificate source target environment width place inventory
    loopBudget callFuel syntaxBudget)

noncomputable def leaf := TargetExecution.densityLeaf (AddressedExecution.model width place)
  c.code (InventoryDeliveryModel.delivery c.physicalLayout c.block)

noncomputable def observation (initial : CReg → Nat → Bool) := GuardedObservation.observe
  (CursorObservationFamily.generate c.code dataCapacity sourceWidth width place inventory
    c.physicalLayout c.block) initial

theorem correct
    (sourceChecked : CanonicalPreparation.check dataCapacity sourceWidth
      (SourceExecution.expand source.gadgets callFuel
        (CheckedExecution.sourceContext environment) c.body) = true)
    (ready : CursorReachability.Available c.code dataCapacity sourceWidth inventory
      (DynamicFileStructure.initialCursor environment))
    (initial : CReg → Nat → Bool) (state : GuardedObservation.State (Density width))
    (hs : DynamicPreparationSimulation.AtCursor
      (AddressedExecution.GlobalSpace c.code width place inventory)
      (DynamicFileStructure.initialCursor environment) state) :
    let outputs := c.replay.plan.run (leaf c) state
    GuardedTargetExecution.denote (leaf c) target.gadgets syntaxBudget callFuel
        (CheckedExecution.targetContext environment) target.body state.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) source.gadgets
      callFuel (CheckedExecution.sourceContext environment) c.body
        (observation (dataCapacity := dataCapacity) (sourceWidth := sourceWidth) c initial state) =
      .ok (outputs.map (observation (dataCapacity := dataCapacity)
        (sourceWidth := sourceWidth) c initial)) ∧
    (∀ next ∈ outputs,
      DynamicPreparationSimulation.Invariant
        (AddressedExecution.GlobalSpace c.code width place inventory) c.replay.after next ∧
      CursorReachability.Available c.code dataCapacity sourceWidth inventory next.cursor) ∧
    (∀ event : (CReg → Nat → Bool) → Bool,
      ExecutionObservation.eventWeight event (outputs.map
        (observation (dataCapacity := dataCapacity) (sourceWidth := sourceWidth) c initial)) =
      ExecutionObservation.eventWeight event (outputs.map (fun next ↦
        ExecutionSimulation.observe next.cursor.records initial next.physical))) := by
  have hc : ((DynamicPreparationMatch.spine c.tree).flatMap GuardedTargetExecution.atoms).all
      (DynamicFileStructure.checkAction c.code width place inventory) = true := by
    simpa only [CursorReachability.atoms_spine] using! c.actions
  have locals := CursorReplayLocals.plan c.physicalLayout c.block initial c.replay.plan
    sourceChecked hc (fun next hn ↦ by simpa only [List.mem_singleton.mp hn] using! ready)
  have result := DynamicReplaySimulation.certified_correct c.replay
    (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) (leaf c)
    (CursorObservationFamily.generate c.code dataCapacity sourceWidth width place inventory
      c.physicalLayout c.block) initial
    (AddressedExecution.GlobalSpace c.code width place inventory) locals state hs
  have available := (CursorReachability.file c ready).1
  refine ⟨c.executed (leaf c) state, ?_, ?_, ?_⟩
  · rw [← SourceExecution.run_expand]
    exact result.2.1
  · intro next hn
    exact ⟨result.2.2 next hn, available next.cursor (result.2.2 next hn).1⟩
  · intro event
    exact CursorReplayProbability.events c.physicalLayout c.block initial _
      (fun next hn ↦ available next.cursor (result.2.2 next hn).1)
      (fun next hn ↦ (result.2.2 next hn).2) event

#verify_clean correct

end FormalRV.Compile.CursorFileExecution
