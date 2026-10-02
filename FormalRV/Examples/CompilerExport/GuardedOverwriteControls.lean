import FormalRV.Examples.CompilerExport.GuardedOverwriteLocals

/-!
The actual guarded overwrite implements the canonical source instrument with a different
active-port decoder on each outcome branch. Unused physical storage need not be clean.
-/

namespace FormalRV.CompilerArtifactTests.GuardedOverwriteControls

open FormalRV.QParamPPM FormalRV.Compile
open PreparationExecution ObservedPreparationExecution GuardedOverwriteModel GuardedOverwriteLocals

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem tracked_local (initial : CReg → Nat → Bool)
    (before after : GuardedPreparationCursor.Cursor)
    (program : QParamPPMAST) (target : TargetExecution.Action)
    (matched : PreparationMatch.Atom code GuardedOverwrite.target.mergedDecls before.matching
      (.leaf ctx program) target after.matching)
    (compatible : AtomCompatible (CanonicalPreparation.model 0 1) (AddressedExecution.model 2 place)
      code services portObservation before.ports (.leaf ctx program))
    (sourceChecked : CanonicalPreparation.check 0 1 (.leaf ctx program) = true)
    (targetChecked : PreparationMatch.quantumCheck code 2 place inventory target = true)
    (next : nextCursor target before = after) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 0 1)
      (GuardedObservation.observe observations initial) (atCursor before) (atCursor after)
      (.leaf ctx program) (tracked target) := by
  intro state hs
  rcases state with ⟨cursor, physical⟩
  change cursor = before at hs
  subst cursor
  constructor
  · rw [local_correct before after program target matched compatible sourceChecked targetChecked]
    congr 1
    simp only [tracked, List.map_map, Function.comp_def, next]
  · intro result hr
    obtain ⟨output, _, rfl⟩ := List.mem_map.mp hr
    exact next

theorem first_simulates (initial : CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 0 1)
      (GuardedObservation.observe observations initial) (atCursor c0) (atCursor c1)
      (.leaf ctx (.prepMagic .tState (.lit 0)))
      (tracked (.preparation .tState "LogicalAncilla" (0, 1))) :=
  tracked_local initial c0 c1 _ _ firstMatched first_compatible (by decide) (by decide) next_first

theorem measurement_simulates (initial : CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 0 1)
      (GuardedObservation.observe observations initial) (atCursor c1) (atCursor c2)
      (.leaf ctx measureSource) (tracked measurement) :=
  tracked_local initial c1 c2 _ _ measurementMatched measurement_compatible (by decide)
    measurement_checked next_measurement

theorem overwrite_simulates (initial : CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 0 1)
      (GuardedObservation.observe observations initial) (atCursor c2) finished
      (.leaf ctx (.prepMagic .yState (.lit 0)))
      (tracked (.preparation .yState "LogicalAncilla" (1, 2))) := by
  intro state hs
  have h := tracked_local initial c2 (finalCursor true) _ _ overwriteMatched overwrite_compatible
    (by decide) (by decide) next_overwrite state hs
  exact ⟨h.1, fun next hn ↦ ⟨true, h.2 next hn⟩⟩

inductive Atom : (State → Prop) → (State → Prop) →
    SourceExecution.Action → TargetExecution.Action → Prop where
  | first : Atom (atCursor c0) (atCursor c1) (.leaf ctx (.prepMagic .tState (.lit 0)))
      (.preparation .tState "LogicalAncilla" (0, 1))
  | measured : Atom (atCursor c1) (atCursor c2) (.leaf ctx measureSource) measurement
  | overwrite : Atom (atCursor c2) finished (.leaf ctx (.prepMagic .yState (.lit 0)))
      (.preparation .yState "LogicalAncilla" (1, 2))

theorem locals_correct (initial : CReg → Nat → Bool) (before after : State → Prop)
    (source : SourceExecution.Action) (target : TargetExecution.Action)
    (h : Atom before after source target) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf 0 1)
      (GuardedObservation.observe observations initial) before after source (tracked target) := by
  cases h with
  | first => exact first_simulates initial
  | measured => exact measurement_simulates initial
  | overwrite => exact overwrite_simulates initial

def derivation : GuardedExecutionSimulation.Derivation Atom (atCursor c0) finished
    (SourceExecution.expand GuardedOverwrite.source.gadgets 8 ctx sourceBody) tree := by
  rw [tree_shape]
  refine .seq (.leaf .first) (.seq (.leaf .measured) (.targetSkip ?_))
  refine .guard (.targetSkip (.leaf .overwrite)) ?_ ?_
  · intro state hs
    change state.cursor = c2 at hs
    rw [hs]
    rfl
  · intro state hs
    refine ⟨false, ?_⟩
    change state.cursor = c2 at hs
    change { state.cursor with reserved := state.cursor.reserved + 1 } = finalCursor false
    rw [hs]
    rfl

theorem observed_trace (initial : CReg → Nat → Bool) (state : State) :
    Matrix.trace (GuardedObservation.observe observations initial state).quantum =
      Matrix.trace state.physical.quantum :=
  (PreparationTrace.trace_preserving_iff _).mp (observations_trace state.cursor.addressing) _

theorem event_weights (initial : CReg → Nat → Bool) (event : (CReg → Nat → Bool) → Bool)
    (outputs : List State) :
    ExecutionObservation.eventWeight event
      (outputs.map (GuardedObservation.observe observations initial)) =
        ExecutionObservation.eventWeight event (outputs.map fun state ↦
          ExecutionSimulation.observe state.cursor.records initial state.physical) := by
  unfold ExecutionObservation.eventWeight
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro state _
  change (if event (ExecutionSimulation.observe state.cursor.records initial state.physical).records
      then Matrix.trace (GuardedObservation.observe observations initial state).quantum else 0) = _
  rw [observed_trace]
  rfl

/-- Complete branchwise correctness for arbitrary physical input, even when the two physical
blocks are entangled. Observation follows the actual branch's active address, never its cursor. -/
theorem actual_guarded_overwrite_correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density) :
    ∃ outputs : List State,
      GuardedTargetExecution.denote physicalLeaf GuardedOverwrite.target.gadgets 128 8
        (CheckedExecution.targetContext {}) GuardedOverwrite.target.body ⟨ρ, outcomes⟩ =
          .ok (outputs.map GuardedObservation.State.physical) ∧
      Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) GuardedOverwrite.source.gadgets
        8 ctx sourceBody ⟨PreparationRebindControls.obsFirst.run ρ, initial⟩ =
          .ok (outputs.map (GuardedObservation.observe observations initial)) ∧
      (∀ next ∈ outputs, finished next) ∧
      (∀ next ∈ outputs, next.cursor.reserved = 2) ∧
      (∀ next ∈ outputs, Matrix.trace (GuardedObservation.observe observations initial next).quantum =
        Matrix.trace next.physical.quantum) := by
  obtain ⟨outputs, ht, hs, hf⟩ := GuardedExecutionSimulation.compiled_execution_correct
    (P := Fin 4) (L := Fin 2) Atom (CanonicalPreparation.sourceLeaf 0 1) physicalLeaf observations
    initial tracked tracked_erases (locals_correct initial)
    GuardedOverwrite.source.gadgets GuardedOverwrite.target.gadgets ctx
    (CheckedExecution.targetContext {}) sourceBody GuardedOverwrite.target.body
    8 8 128 tree expanded (atCursor c0) finished derivation ⟨c0, ⟨ρ, outcomes⟩⟩ rfl
  refine ⟨outputs, ht, ?_, hf, ?_, fun next _ ↦ observed_trace initial next⟩
  · exact hs
  · intro next hn
    obtain ⟨taken, hc⟩ := hf next hn
    rw [hc]
    exact final_reserved taken

/-- The caller supplies only a logical input. The explicit initial encoder and both output
decoders are checked, and each physical branch has the canonical logical branch's weight. -/
theorem actual_encoded_guarded_overwrite_correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    PreparationRebindControls.initialEncoding.matrix.conjTranspose *
      PreparationRebindControls.initialEncoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code ∧
    ∃ outputs : List State,
      GuardedTargetExecution.denote physicalLeaf GuardedOverwrite.target.gadgets 128 8
        (CheckedExecution.targetContext {}) GuardedOverwrite.target.body
        ⟨EncodingIsometry.encodeDensity PreparationRebindControls.initialEncoding.matrix ρ, outcomes⟩ =
          .ok (outputs.map GuardedObservation.State.physical) ∧
      Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) GuardedOverwrite.source.gadgets
        8 ctx sourceBody ⟨ρ, initial⟩ =
          .ok (outputs.map (GuardedObservation.observe observations initial)) ∧
      (∀ next ∈ outputs, finished next) ∧
      (∀ next ∈ outputs, next.cursor.reserved = 2) ∧
      (∀ next ∈ outputs, Matrix.trace (GuardedObservation.observe observations initial next).quantum =
        Matrix.trace next.physical.quantum) := by
  refine ⟨PreparationRebindControls.initialEncoding.isometry,
    PreparationRebindControls.receipt.rank.rank_correct,
    PreparationRebindControls.receipt.rank.signed_consistent, ?_⟩
  have h := actual_guarded_overwrite_correct initial outcomes
    (EncodingIsometry.encodeDensity PreparationRebindControls.initialEncoding.matrix ρ)
  have hi : PreparationRebindControls.obsFirst.run
      (EncodingIsometry.encodeDensity PreparationRebindControls.initialEncoding.matrix ρ) = ρ :=
    PreparationInitial.Certificate.correct _ _ PreparationRebindControls.initialObservation ρ
  rw [hi] at h
  exact h

#verify_clean tracked_local
#verify_clean first_simulates
#verify_clean measurement_simulates
#verify_clean overwrite_simulates
#verify_clean locals_correct
#verify_clean derivation
#verify_clean observed_trace
#verify_clean event_weights
#verify_clean actual_guarded_overwrite_correct
#verify_clean actual_encoded_guarded_overwrite_correct

end FormalRV.CompilerArtifactTests.GuardedOverwriteControls
