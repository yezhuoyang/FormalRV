import FormalRV.Compile.Execution.EncodedExecution

/-!
# Observable consequences of the checked logical encoder

This module states the observable consequences of the checked logical encoder. Decoding
(`decodeState`) returns the actual logical source branch density (`decode_branches`), and every
Boolean event on the source-visible C/M records has the same weight (`eventWeight_branches`);
`logical_execution_correct` combines them. These statements retain unnormalized branches and
therefore retain their probabilities.
-/

namespace FormalRV.Compile.ExecutionObservation

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation
open AddressedPauliMatrix (Placement Density)
open EncodingIsometry
open ExecutionSimulation (observe)

variable {L P : Type*} [Fintype L] [Fintype P] [DecidableEq L]

noncomputable def decodeState (E : Matrix P L ℂ) (state : Instrument.State (Matrix P P ℂ)) :
    Instrument.State (Matrix L L ℂ) :=
  { quantum := E.conjTranspose * state.quantum * E, records := state.records }

theorem decode_stateMap (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (state : Instrument.State (Matrix L L ℂ)) :
    decodeState E (EncodingSimulation.stateMap E state) = state := by
  cases state
  simp only [decodeState, EncodingSimulation.stateMap, encodeDensity, Matrix.mul_assoc,
    ← Matrix.mul_assoc E.conjTranspose E, hE, Matrix.one_mul, Matrix.mul_one]

/-- An arbitrary event may inspect any or all source C/M records. -/
noncomputable def eventWeight (event : (CReg → Nat → Bool) → Bool)
    (states : List (Instrument.State (Matrix L L ℂ))) : ℂ :=
  (states.map fun state ↦ if event state.records then Matrix.trace state.quantum else 0).sum

theorem eventWeight_stateMap (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (event : (CReg → Nat → Bool) → Bool)
    (states : List (Instrument.State (Matrix L L ℂ))) :
    eventWeight event (states.map (EncodingSimulation.stateMap E)) = eventWeight event states := by
  simp only [eventWeight, List.map_map, Function.comp_def, EncodingSimulation.stateMap,
    trace_encode E hE]

theorem decode_branches (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (logical : List (Instrument.State (Matrix L L ℂ)))
    (physical : List (Instrument.State (Matrix P P ℂ)))
    (h : physical = logical.map (EncodingSimulation.stateMap E)) :
    physical.map (decodeState E) = logical := by
  rw [h]
  simp [List.map_map, Function.comp_def, decode_stateMap E hE]

theorem eventWeight_branches (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (logical : List (Instrument.State (Matrix L L ℂ)))
    (physical : List (Instrument.State (Matrix P P ℂ)))
    (h : physical = logical.map (EncodingSimulation.stateMap E))
    (event : (CReg → Nat → Bool) → Bool) :
    eventWeight event physical = eventWeight event logical := by
  rw [h, eventWeight_stateMap E hE]

/-- Decoded target execution is exactly the independently interpreted logical source,
including every unnormalized branch and every source-visible record. -/
theorem logical_execution_correct
    {source : SourceFile} {target : File} {environment : Environment}
    {physicalWidth logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (c : EncodedExecution.Certificate source target environment physicalWidth logicalWidth place
      inventory loopBudget callFuel syntaxBudget)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (Density physicalWidth))
    (ρ : Density logicalWidth) (outcomes : TargetExecution.Pair → Bool) :
    ∃ after logicalOutputs,
      Instrument.eval
          (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel c.encoding.witness)
            c.ranked.execution.code (CheckedExecution.addressing environment))
          source.gadgets callFuel (CheckedExecution.sourceContext environment)
          c.ranked.execution.body
          (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
        (TargetExecution.denote
            (TargetExecution.densityLeaf (AddressedExecution.model physicalWidth place)
              c.ranked.execution.code delivery)
            target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
            target.body { quantum := encodeDensity c.encoding.matrix ρ, outcomes := outcomes }).map
          (List.map (fun branch ↦ decodeState c.encoding.matrix (observe after initial branch))) =
            .ok logicalOutputs := by
  obtain ⟨hE, _, _, after, logical, physical, ht, hs, heq, _⟩ :=
    c.correct initial delivery ρ outcomes
  refine ⟨after, logical, hs, ?_⟩
  rw [ht]
  simp only [Except.map]
  congr 1
  have hd := decode_branches c.encoding.matrix hE logical
    (physical.map (observe after initial)) heq
  simpa only [List.map_map, Function.comp_def] using hd

#verify_clean decode_stateMap
#verify_clean eventWeight_stateMap
#verify_clean decode_branches
#verify_clean eventWeight_branches
#verify_clean logical_execution_correct

end FormalRV.Compile.ExecutionObservation
