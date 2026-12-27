import FormalRV.Compile.Target.SparseReplayProducer
import FormalRV.Compile.FileCertificate.CursorReplayLocals

/-!
# Quantum leaf laws for sparse replay

This module derives all quantum leaf laws and reachable layouts for sparse replay from finite checks
(`Plan.quantum_laws`, `quantumLeaf`, `observation`, `Certificate.quantum_correct`). Unused allocation slots are
skipped without activating source ports or changing records.
-/

namespace FormalRV.Compile.SparseReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open AddressedPauliMatrix TranslationValidation
open CursorReachability (Available)
open GuardedObservation (State)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {place : Placement}
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code) (initial : CReg → Nat → Bool)

theorem Plan.quantum_laws (p : Plan code decls before source target after)
    (sourceBounds : CanonicalPreparation.check dataCapacity sourceWidth source = true)
    (checked : (target.flatMap GuardedTargetExecution.atoms).all
      (DynamicFileStructure.checkAction code width place inventory) = true)
    (ready : ∀ c ∈ before, Available code dataCapacity sourceWidth inventory c) :
    (∀ c ∈ after, Available code dataCapacity sourceWidth inventory c) ∧
      LocalLaws (CursorReplayLocals.Law (dataCapacity := dataCapacity)
        (sourceWidth := sourceWidth) layout block initial) p := by
  induction p with
  | checked plan =>
      exact ⟨(CursorReachability.plan plan (CursorReachability.checks plan checked) ready).1,
        CursorReplayLocals.plan layout block initial plan sourceBounds checked ready⟩
  | reserve amount inside ih =>
      apply ih sourceBounds checked
      intro c hc
      obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hc
      exact CursorReachability.reserved (ready old ho) _
  | seq left right ihl ihr =>
      simp only [CanonicalPreparation.check, Bool.and_eq_true] at sourceBounds
      simp only [List.flatMap_append, List.all_append, Bool.and_eq_true] at checked
      have hl := ihl sourceBounds.1 checked.1 ready
      have hr := ihr sourceBounds.2 checked.2 hl.1
      exact ⟨hr.1, hl.2, hr.2⟩
  | @guard before taken ctx site body target pair amount inside selector ih =>
      have hc : ((DynamicPreparationMatch.spine target).flatMap GuardedTargetExecution.atoms).all
          (DynamicFileStructure.checkAction code width place inventory) = true := by
        simpa [CursorReachability.atoms_spine, GuardedTargetExecution.atoms] using! checked
      have hi := ih sourceBounds hc ready
      refine ⟨?_, hi.2⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hi.1 c hc
      · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hc
        exact CursorReachability.reserved (ready old ho) _

noncomputable def quantumLeaf := TargetExecution.densityLeaf (AddressedExecution.model width place)
  code (InventoryDeliveryModel.delivery layout block)

noncomputable def observation := GuardedObservation.observe
  (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
    layout block) initial

/-- Both executions use the same automatically generated replay outputs. All quantum laws
and intermediate cursor layouts follow from finite source, action, and entry-layout checks. -/
theorem Certificate.quantum_correct (c : Certificate code decls before source target)
    (sourceBounds : CanonicalPreparation.check dataCapacity sourceWidth source = true)
    (checked : (GuardedTargetExecution.atoms target).all
      (DynamicFileStructure.checkAction code width place inventory) = true)
    (ready : ∀ c ∈ before, Available code dataCapacity sourceWidth inventory c)
    (state : State (Density width))
    (hs : DynamicPreparationSimulation.Invariant
      (AddressedExecution.GlobalSpace code width place inventory) before state) :
    let outputs := c.plan.run (quantumLeaf layout block) state
    outputs.map State.physical = GuardedTargetExecution.run
        (quantumLeaf layout block) target state.physical ∧
      SourceExecution.run (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) source
        (observation (dataCapacity := dataCapacity) (sourceWidth := sourceWidth)
          layout block initial state) =
        .ok (outputs.map (observation (dataCapacity := dataCapacity) (sourceWidth := sourceWidth)
          layout block initial)) ∧
      ∀ next ∈ outputs,
        DynamicPreparationSimulation.Invariant
          (AddressedExecution.GlobalSpace code width place inventory) c.after next ∧
        Available code dataCapacity sourceWidth inventory next.cursor := by
  have hc : ((DynamicPreparationMatch.spine target).flatMap GuardedTargetExecution.atoms).all
      (DynamicFileStructure.checkAction code width place inventory) = true := by
    simpa only [CursorReachability.atoms_spine] using! checked
  have laws := c.plan.quantum_laws layout block initial sourceBounds hc ready
  have result := c.plan.correct (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth)
    (quantumLeaf layout block)
    (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
      layout block) initial (AddressedExecution.GlobalSpace code width place inventory)
    laws.2 state hs
  exact ⟨c.erases _ state, result.1, fun next hn ↦
    ⟨result.2 next hn, laws.1 next.cursor (result.2 next hn).1⟩⟩

#verify_clean Plan.quantum_laws
#verify_clean Certificate.quantum_correct

end FormalRV.Compile.SparseReplay
