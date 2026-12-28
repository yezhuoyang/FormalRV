import FormalRV.Examples.CompilerExport.PreparationRebindControls
import FormalRV.Compile.Preparation.PhysicalPreparation

/-! The repeated-preparation example also preserves actual physical branch weights. -/

namespace FormalRV.CompilerArtifactTests.PreparationPhysicalControls

open FormalRV.QParamPPM
open FormalRV.Compile
open PreparationExecution ObservedPreparationExecution
open PreparationRebindControls
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem obsFirst_trace : PreparationTrace.TracePreserving obsFirst := by
  unfold PreparationTrace.TracePreserving PreparationTrace.gram
  have h0 : obsFirst.operator (0 : Fin 2) =
      (!![1, 0, 0, 0; 0, 0, 1, 0] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : obsFirst.operator (1 : Fin 2) =
      (!![0, 1, 0, 0; 0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Fin.sum_univ_two, h0, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem obsSecond_trace : PreparationTrace.TracePreserving obsSecond := by
  unfold PreparationTrace.TracePreserving PreparationTrace.gram
  have h0 : obsSecond.operator (0 : Fin 2) =
      (!![1, 0, 0, 0; 0, 1, 0, 0] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : obsSecond.operator (1 : Fin 2) =
      (!![0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Fin.sum_univ_two, h0, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem observations_trace (ports : Ports) : PreparationTrace.TracePreserving (observations ports) := by
  unfold observations
  split
  · exact obsFirst_trace
  · exact obsSecond_trace

theorem services_normalized : ∀ action ∈ receipt.instructions,
    PreparationTrace.DeliveryNormalized services action := by
  intro action ha
  change action ∈ [TargetExecution.Action.preparation .tState "LogicalAncilla" (0, 1),
    .preparation .yState "LogicalAncilla" (1, 2), measurementAction] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    simp
  · change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    simp
  · trivial

theorem projected_compatible : PreparationProjectedExecution.Compatible
    (AddressedExecution.checks code 2 place inventory) logical (AddressedExecution.model 2 place)
    code RepeatPreparation.target.mergedDecls services observations receipt.matched :=
  PreparationProjectedExecution.compatible_of_original _ logical (AddressedExecution.model 2 place)
    code RepeatPreparation.target.mergedDecls services observations compatible

noncomputable def evidence : PhysicalPreparation.Evidence (logicalWidth := 1) receipt logical services observations where
  compatible := projected_compatible
  servicesValid := services_valid
  servicesNormalized := services_normalized
  encoding := initialEncoding
  initialObservation := initialObservation
  finalObservation := (observations_trace receipt.after.ports).certificate _

/-- Every delivered named state uses an isometric encoder, and no discarded old block can
hide a changed branch weight. The input operator and all visible record events are arbitrary. -/
theorem actual_repeated_preparation_physical_correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : AddressedPauliMatrix.Density 1) :
    initialEncoding.matrix.conjTranspose * initialEncoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code ∧
    ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
        RepeatPreparation.target.gadgets 128 8 (CheckedExecution.targetContext {}) RepeatPreparation.target.body
        { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes } = .ok outputs ∧
      Instrument.eval (sourceLeaf logical) RepeatPreparation.source.gadgets 8
        (CheckedExecution.sourceContext {}) body { quantum := ρ, records := initial } =
          .ok (outputs.map (observeState (observations finalCursor.ports) finalCursor.records initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code 2 place inventory) outputs ∧
      (∀ state ∈ outputs, Matrix.trace ((observations finalCursor.ports).run state.quantum) =
        Matrix.trace state.quantum) ∧
      (∀ event : (CReg → Nat → Bool) → Bool,
        ExecutionObservation.eventWeight event
          (outputs.map (observeState (observations finalCursor.ports) finalCursor.records initial)) =
        ExecutionObservation.eventWeight event (outputs.map (ExecutionSimulation.observe finalCursor.records initial))) :=
  PhysicalPreparation.Evidence.correct (logicalWidth := 1) receipt logical services observations evidence initial outcomes ρ

#verify_clean obsFirst_trace
#verify_clean obsSecond_trace
#verify_clean observations_trace
#verify_clean services_normalized
#verify_clean projected_compatible
#verify_clean actual_repeated_preparation_physical_correct

end FormalRV.CompilerArtifactTests.PreparationPhysicalControls
