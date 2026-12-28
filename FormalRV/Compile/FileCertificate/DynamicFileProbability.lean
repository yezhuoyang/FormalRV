import FormalRV.Compile.FileCertificate.DynamicFileQuantum

/-!
# Normalized branch instruments for generated file execution

This module proves `normalized`: normalized declared inputs give normalized, positive branch
instruments for the same generated file execution, so every source-record event has probability in
`[0, 1]`.
-/

namespace FormalRV.Compile.DynamicFileProbability

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open AddressedPauliMatrix TranslationValidation
open scoped ComplexOrder

variable {source : SourceFile} {target : File} {environment : Environment}
  {width dataCapacity sourceWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}
  (c : DynamicFileQuantum.Certificate source target environment width dataCapacity sourceWidth
    place inventory loopBudget callFuel syntaxBudget)

theorem normalized (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density c.inputWidth) (positive : ρ.PosSemidef) (normalized : Matrix.trace ρ = 1) :
    let start : GuardedObservation.State (Density width) :=
      ⟨DynamicFileStructure.initialCursor environment,
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) start
    let observed := outputs.map (CursorFileExecution.observation (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) c.structural initial)
    (∀ next ∈ observed, next.quantum.PosSemidef) ∧
      (observed.map (fun next ↦ Matrix.trace next.quantum)).sum = 1 ∧
      ∀ event : (CReg → Nat → Bool) → Bool,
        0 ≤ ExecutionObservation.eventWeight event observed ∧
          ExecutionObservation.eventWeight event observed ≤ 1 := by
  let start : GuardedObservation.State (Density width) :=
    ⟨DynamicFileStructure.initialCursor environment,
      ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
  let outputs := c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) start
  let observe := CursorFileExecution.observation (dataCapacity := dataCapacity)
    (sourceWidth := sourceWidth) c.structural initial
  have hv := CursorDeclaredInput.globalSpace c.cursor environment.dataOffset c.inputWidth
    c.inputBounds c.capacity c.structural.physicalLayout c.structural.block ρ
  have hp := positive.mul_mul_conjTranspose_same c.encoder
  have physical := InventoryExecutionProperties.guarded c.structural.physicalLayout
    c.structural.block c.structural.tree c.structural.actions start.physical hv hp
  have erased := c.structural.replay.erases (CursorFileExecution.leaf c.structural) start
  have result := c.correct initial outcomes ρ
  have sourcePositive : ∀ next ∈ outputs.map observe, next.quantum.PosSemidef := by
    intro next hn
    obtain ⟨state, hs, rfl⟩ := List.mem_map.mp hn
    have hm : state.physical ∈ GuardedTargetExecution.run
        (CursorFileExecution.leaf c.structural) c.structural.tree start.physical := by
      rw [← erased]
      exact List.mem_map.mpr ⟨state, hs, rfl⟩
    exact PreparationPositivity.kraus_positive _ _ (physical.1 state.physical hm).2
  have physicalMass : PreparationMass.mass (outputs.map GuardedObservation.State.physical) = 1 := by
    rw [erased]
    exact physical.2.trans ((EncodingIsometry.trace_encode c.encoder c.isometry ρ).trans normalized)
  have sourceMass : ((outputs.map observe).map (fun next ↦ Matrix.trace next.quantum)).sum = 1 := by
    have he := result.2.2.2 (fun _ ↦ true)
    simp only [ExecutionObservation.eventWeight, ite_true] at he
    have he' : ((outputs.map observe).map (fun next ↦ Matrix.trace next.quantum)).sum =
        PreparationMass.mass (outputs.map GuardedObservation.State.physical) := by
      simpa only [PreparationMass.mass, List.map_map] using! he
    exact he'.trans physicalMass
  refine ⟨sourcePositive, sourceMass, ?_⟩
  intro event
  have he := PreparationPositivity.event_interval (outputs.map observe) sourcePositive event
  rwa [sourceMass] at he

#verify_clean normalized

end FormalRV.Compile.DynamicFileProbability
