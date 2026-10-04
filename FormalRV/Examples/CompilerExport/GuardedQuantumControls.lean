import FormalRV.Examples.CompilerExport.GuardedQuantumModel
import FormalRV.Examples.CompilerExport.GuardedQuantumProducts
import FormalRV.Compile.Preparation.PreparationTrace
import FormalRV.Examples.CompilerExport.PreparationDeliveryControls

namespace FormalRV.CompilerArtifactTests.GuardedQuantumControls

open FormalRV.QParamPPM FormalRV.Compile
open PreparationExecution ObservedPreparationExecution
open GuardedQuantumModel

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev ctx := CheckedExecution.sourceContext {}
def measureData : QParamPPMAST := .measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩
def measureAncilla : QParamPPMAST := .measP [⟨.lit 1, .z, .anc⟩] ⟨.lit 1, .c⟩

theorem y_rebind : c1.prepare true .yState 0 = c2 := by
  have h : (c1.ports.bind .yState 0).addressing = addressing := by
    apply congrArg (ExecutionMatch.Addressing.mk "LogicData")
    funext i
    by_cases hi : i = 0
    · subst i; rfl
    · rw [if_neg (by simp only [arity]; omega)]
      rfl
  unfold GuardedPreparationCursor.Cursor.prepare
  rw [if_pos rfl, h]
  rfl

theorem t_rebind : c2.prepare true .tState 1 = c3 := by
  have h : (c2.ports.bind .tState 1).addressing = addressing := by
    apply congrArg (ExecutionMatch.Addressing.mk "LogicData")
    funext i
    by_cases hi : i = 1
    · subst i; rfl
    · rw [if_neg (by simp only [arity]; omega)]
      rfl
  unfold GuardedPreparationCursor.Cursor.prepare
  rw [if_pos rfl, h]
  rfl

theorem y_local (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (state : TargetExecution.State Density) :
    SourceExecution.run (CanonicalPreparation.sourceLeaf 1 3) (.leaf ctx (.prepMagic .yState (.lit 0)))
      (ExecutionSimulation.observe c1.records initial state) =
        .ok ((physicalLeaf (.preparation .yState "LogicalAncilla" (0, 1)) state).map
          (ExecutionSimulation.observe c2.records initial)) := by
  simp only [SourceExecution.run, CanonicalPreparation.sourceLeaf]
  change (match CanonicalPreparation.carrier 1 3 .yState 0 with
    | none => Except.error Instrument.Error.unsupportedLeaf
    | some c => Except.ok [{ ExecutionSimulation.observe c1.records initial state with
        quantum := c.carrier.targetChannel state.quantum }]) = _
  rw [source_y]
  rfl

theorem t_local (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (state : TargetExecution.State Density) :
    SourceExecution.run (CanonicalPreparation.sourceLeaf 1 3) (.leaf ctx (.prepMagic .tState (.lit 1)))
      (ExecutionSimulation.observe c2.records initial state) =
        .ok ((physicalLeaf (.preparation .tState "LogicalAncilla" (1, 2)) state).map
          (ExecutionSimulation.observe c3.records initial)) := by
  simp only [SourceExecution.run, CanonicalPreparation.sourceLeaf]
  change (match CanonicalPreparation.carrier 1 3 .tState 1 with
    | none => Except.error Instrument.Error.unsupportedLeaf
    | some c => Except.ok [{ ExecutionSimulation.observe c2.records initial state with
        quantum := c.carrier.targetChannel state.quantum }]) = _
  rw [source_t]
  rfl

private theorem tracked_local (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (before after : GuardedPreparationCursor.Cursor)
    (source : SourceExecution.Action) (target : TargetExecution.Action)
    (next : nextCursor target before = after)
    (hlaw : ∀ state : TargetExecution.State Density,
      SourceExecution.run (CanonicalPreparation.sourceLeaf 1 3) source
        (ExecutionSimulation.observe before.records initial state) =
          .ok ((physicalLeaf target state).map (ExecutionSimulation.observe after.records initial))) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 1 3)
      (GuardedObservation.observe observations initial) (atCursor before) (atCursor after)
      source (tracked target) := by
  intro state hs
  change state.cursor = before at hs
  constructor
  · rw [observed, hs, hlaw]
    simp only [tracked, List.map_map]
    congr 1
    apply List.map_congr_left
    intro physical _
    rw [Function.comp_apply, observed]
    simp only [hs, next]
  · intro result hr
    obtain ⟨physical, _, rfl⟩ := List.mem_map.mp hr
    change nextCursor target state.cursor = after
    rw [hs]
    exact next

theorem y_simulates (initial : FormalRV.QParamPPM.CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 1 3)
      (GuardedObservation.observe observations initial) (atCursor c1) (atCursor c2)
      (.leaf ctx (.prepMagic .yState (.lit 0)))
      (tracked (.preparation .yState "LogicalAncilla" (0, 1))) :=
  tracked_local initial c1 c2 _ _ next_y (y_local initial)

theorem t_simulates (initial : FormalRV.QParamPPM.CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 1 3)
      (GuardedObservation.observe observations initial) (atCursor c2) (atCursor c3)
      (.leaf ctx (.prepMagic .tState (.lit 1)))
      (tracked (.preparation .tState "LogicalAncilla" (1, 2))) :=
  tracked_local initial c2 c3 _ _ next_t (t_local initial)

def firstMatched : ExecutionMatch.Atom code GuardedPreparation.target.mergedDecls addressing
    c0.records (.leaf ctx measureData) firstMeasurement c1.records :=
  ((ExecutionMatch.checkAtom code GuardedPreparation.target.mergedDecls addressing c0.records
    (.leaf ctx measureData) firstMeasurement).get (by decide)).property

def lastMatched : ExecutionMatch.Atom code GuardedPreparation.target.mergedDecls addressing
    c3.records (.leaf ctx measureAncilla) lastMeasurement c4.records :=
  ((ExecutionMatch.checkAtom code GuardedPreparation.target.mergedDecls addressing c3.records
    (.leaf ctx measureAncilla) lastMeasurement).get (by decide)).property

theorem first_local (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (state : TargetExecution.State Density) :
    SourceExecution.run (CanonicalPreparation.sourceLeaf 1 3) (.leaf ctx measureData)
      (ExecutionSimulation.observe c0.records initial state) =
        .ok ((physicalLeaf firstMeasurement state).map
          (ExecutionSimulation.observe c1.records initial)) := by
  have h := ExecutionLaws.Atom.correct code GuardedPreparation.target.mergedDecls addressing
    3 place inventory initial (delivery services) firstMatched
    GuardedCanonicalProducts.first_measurement_checked state (global_space state.quantum)
  simpa only [SourceExecution.run, measureData, GuardedCanonicalProducts.canonical_data_leaf,
    TargetExecution.run, List.flatMap_cons, List.flatMap_nil, List.singleton_append,
    List.flatMap_singleton', physicalLeaf] using h.1

theorem last_local (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (state : TargetExecution.State Density) :
    SourceExecution.run (CanonicalPreparation.sourceLeaf 1 3) (.leaf ctx measureAncilla)
      (ExecutionSimulation.observe c3.records initial state) =
        .ok ((physicalLeaf lastMeasurement state).map
          (ExecutionSimulation.observe c4.records initial)) := by
  have h := ExecutionLaws.Atom.correct code GuardedPreparation.target.mergedDecls addressing
    3 place inventory initial (delivery services) lastMatched
    GuardedCanonicalProducts.last_measurement_checked state (global_space state.quantum)
  simpa only [SourceExecution.run, measureAncilla, GuardedCanonicalProducts.canonical_anc_leaf,
    TargetExecution.run, List.flatMap_cons, List.flatMap_nil, List.singleton_append,
    List.flatMap_singleton', physicalLeaf] using h.1

theorem first_simulates (initial : FormalRV.QParamPPM.CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 1 3)
      (GuardedObservation.observe observations initial) (atCursor c0) (atCursor c1)
      (.leaf ctx measureData) (tracked firstMeasurement) :=
  tracked_local initial c0 c1 _ _ next_first (first_local initial)

theorem last_simulates (initial : FormalRV.QParamPPM.CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 1 3)
      (GuardedObservation.observe observations initial) (atCursor c3) (atCursor c4)
      (.leaf ctx measureAncilla) (tracked lastMeasurement) :=
  tracked_local initial c3 c4 _ _ next_last (last_local initial)

inductive Atom : (State → Prop) → (State → Prop) →
    SourceExecution.Action → TargetExecution.Action → Prop where
  | first : Atom (atCursor c0) (atCursor c1) (.leaf ctx measureData) firstMeasurement
  | y : Atom (atCursor c1) (atCursor c2) (.leaf ctx (.prepMagic .yState (.lit 0)))
      (.preparation .yState "LogicalAncilla" (0, 1))
  | t : Atom (atCursor c2) (atCursor c3) (.leaf ctx (.prepMagic .tState (.lit 1)))
      (.preparation .tState "LogicalAncilla" (1, 2))
  | last : Atom (atCursor c3) (atCursor c4) (.leaf ctx measureAncilla) lastMeasurement

theorem locals_correct (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (before after : State → Prop) (source : SourceExecution.Action) (target : TargetExecution.Action)
    (h : Atom before after source target) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 1 3)
      (GuardedObservation.observe observations initial) before after source (tracked target) := by
  cases h with
  | first => exact first_simulates initial
  | y => exact y_simulates initial
  | t => exact t_simulates initial
  | last => exact last_simulates initial

def derivation : GuardedExecutionSimulation.Derivation Atom (atCursor c0) (atCursor c4)
    (SourceExecution.expand GuardedPreparation.source.gadgets 8 ctx sourceBody) tree := by
  rw [tree_shape]
  refine .seq (.leaf .first) (.seq ?_ (.seq (.leaf .t) (.targetSkip (.leaf .last))))
  refine .guard (.targetSkip (.leaf .y)) ?_ ?_
  · intro state hs
    change state.cursor = c1 at hs
    rw [hs]
    rfl
  · intro state hs
    change state.cursor = c1 at hs
    change { state.cursor with reserved := state.cursor.reserved + 1 } = c2
    rw [hs]
    rfl

theorem y_isometry : (services .yState "LogicalAncilla" (0, 1)).encoder.conjTranspose *
    (services .yState "LogicalAncilla" (0, 1)).encoder = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [delivered_y]
  change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  simp

theorem t_isometry : (services .tState "LogicalAncilla" (1, 2)).encoder.conjTranspose *
    (services .tState "LogicalAncilla" (1, 2)).encoder = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [delivered_t]
  change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  simp

theorem y_trace (ρ : Density) :
    Matrix.trace ((services .yState "LogicalAncilla" (0, 1)).targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace _ y_isometry ρ

theorem t_trace (ρ : Density) :
    Matrix.trace ((services .tState "LogicalAncilla" (1, 2)).targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace _ t_isometry ρ

abbrev surfaceEncoder : ExactCodeEncoder.Certificate code := PreparationDeliveryControls.surfaceEncoder

theorem surface_port (hk : 0 < code.k) :
    CanonicalDelivery.onePort surfaceEncoder hk = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  PreparationDeliveryControls.surface_port hk

noncomputable def y_layout : PreparationDeliveryLayout.Certificate code 3 place inventory
    .yState "LogicalAncilla" (0, 1) (services .yState "LogicalAncilla" (0, 1)) surfaceEncoder where
  accepted := by decide
  logical := by decide
  physical := rfl
  encoder_eq := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (CanonicalDelivery.onePort surfaceEncoder (by decide)).submatrix (finCongr rfl) id
    rw [surface_port]
    rfl
  port_bits := by intro i; fin_cases i <;> rfl
  spectator_bits := by intro i; fin_cases i <;> rfl

noncomputable def t_layout : PreparationDeliveryLayout.Certificate code 3 place inventory
    .tState "LogicalAncilla" (1, 2) (services .tState "LogicalAncilla" (1, 2)) surfaceEncoder where
  accepted := by decide
  logical := by decide
  physical := rfl
  encoder_eq := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (CanonicalDelivery.onePort surfaceEncoder (by decide)).submatrix (finCongr rfl) id
    rw [surface_port]
    rfl
  port_bits := by intro i; fin_cases i <;> rfl
  spectator_bits := by intro i; fin_cases i <;> rfl

/-- All physical measurement branches of the emitted retained guard execute the canonical
source program. The final source observation uses actual newest records. There are no
operator, channel, layout, or branch-equality hypotheses in this concrete theorem. -/
theorem actual_guarded_quantum_correct (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density) :
    ∃ outputs : List State,
      GuardedTargetExecution.denote physicalLeaf GuardedPreparation.target.gadgets 128 8
        (CheckedExecution.targetContext {}) GuardedPreparation.target.body ⟨ρ, outcomes⟩ =
          .ok (outputs.map GuardedObservation.State.physical) ∧
      Instrument.eval (CanonicalPreparation.sourceLeaf 1 3) GuardedPreparation.source.gadgets
        8 ctx sourceBody ⟨ρ, initial⟩ =
          .ok (outputs.map (GuardedObservation.observe observations initial)) ∧
      ∀ next ∈ outputs, next.cursor = c4 := by
  have h := GuardedExecutionSimulation.compiled_execution_correct
    (P := Fin 8) (L := Fin 8) Atom (CanonicalPreparation.sourceLeaf 1 3) physicalLeaf
    observations initial tracked tracked_erases (locals_correct initial)
    GuardedPreparation.source.gadgets GuardedPreparation.target.gadgets ctx
    (CheckedExecution.targetContext {}) sourceBody GuardedPreparation.target.body
    8 8 128 tree expanded (atCursor c0) (atCursor c4) derivation
    ⟨c0, ⟨ρ, outcomes⟩⟩ rfl
  simpa only [observed, c0, ExecutionSimulation.observe, atCursor] using h

#verify_clean y_rebind
#verify_clean t_rebind
#verify_clean y_local
#verify_clean t_local
#verify_clean y_simulates
#verify_clean t_simulates
#verify_clean firstMatched
#verify_clean lastMatched
#verify_clean first_local
#verify_clean last_local
#verify_clean first_simulates
#verify_clean last_simulates
#verify_clean locals_correct
#verify_clean derivation
#verify_clean y_isometry
#verify_clean t_isometry
#verify_clean y_trace
#verify_clean t_trace
#verify_clean y_layout
#verify_clean t_layout
#verify_clean actual_guarded_quantum_correct

end FormalRV.CompilerArtifactTests.GuardedQuantumControls
