import FormalRV.Examples.CompilerExport.PreparationPhysicalControls
import FormalRV.Examples.CompilerExport.PreparationDeliveryControls
import FormalRV.Examples.CompilerExport.PreparationOutputControls
import FormalRV.Compile.Preparation.CanonicalPreparationExecution

/-! Canonical source registers and resets for the actual repeated-preparation artifact. -/

namespace FormalRV.CompilerArtifactTests.PreparationCanonicalControls

open FormalRV.QParamPPM
open FormalRV.Compile
open PreparationExecution ObservedPreparationExecution
open PreparationRebindControls

set_option Elab.async false

noncomputable abbrev canonicalT : LogicalCarrier (Fin 2) .tState :=
  ⟨1, CanonicalPreparation.partition 1 0 1 (by decide)⟩
noncomputable abbrev canonicalY : LogicalCarrier (Fin 2) .yState :=
  ⟨1, CanonicalPreparation.partition 1 0 1 (by decide)⟩

theorem canonical_t_lookup : (CanonicalPreparation.model 0 1).preparation .tState 0 =
    some canonicalT := rfl
theorem canonical_y_lookup : (CanonicalPreparation.model 0 1).preparation .yState 0 =
    some canonicalY := rfl

theorem canonical_t_kraus : carrierKraus canonicalT.carrier = logicalReset (ket .tState) := by
  unfold carrierKraus logicalReset
  congr 1
  funext old
  change (resetKraus canonicalT.carrier.prepared old).submatrix canonicalT.partition
    canonicalT.partition = _
  rw [LogicalCarrier.prepared]
  ext i j
  fin_cases old <;> fin_cases i <;> fin_cases j <;> rfl

theorem canonical_y_kraus : carrierKraus canonicalY.carrier = logicalReset (ket .yState) := by
  unfold carrierKraus logicalReset
  congr 1
  funext old
  change (resetKraus canonicalY.carrier.prepared old).submatrix canonicalY.partition
    canonicalY.partition = _
  rw [LogicalCarrier.prepared]
  ext i j
  fin_cases old <;> fin_cases i <;> fin_cases j <;> rfl

theorem canonical_z : (CanonicalPreparation.model 0 1).product (CheckedExecution.sourceContext {})
    [⟨.lit 0, .z, .anc⟩] = kindMatrix .z := by
  change CanonicalSourceExecution.product 1 [(.z, 0)] = _
  simp only [CanonicalSourceExecution.product, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one]
  have he : ExactCodeEncoder.exactSigned 1 (ExactCodeEncoder.logicalWord 1 .z 0) =
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) GaussianInt) := by decide +kernel
  have hm := congrArg (Matrix.map · GaussianInt.toComplex) he
  rw [ExactCodeEncoder.exactSigned_correct] at hm
  rw [hm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.map_apply, kindMatrix, FormalRV.BQCode.Pauli.toMatrix]

theorem canonical_first :
    AtomCompatible (CanonicalPreparation.model 0 1) (AddressedExecution.model 2 place)
    code services observations before.ports
      (.leaf (CheckedExecution.sourceContext {}) (.prepMagic .tState (.lit 0))) := by
  refine ⟨canonicalT, canonical_t_lookup, ?_⟩
  change Nonempty ((obsFirst.compose
    (carrierKraus (services .tState "LogicalAncilla" (0, 1)))).Equivalent
    ((carrierKraus canonicalT.carrier).compose obsFirst))
  rw [servicesT_kraus, canonical_t_kraus]
  exact ⟨first_diagram _⟩

theorem canonical_second :
    AtomCompatible (CanonicalPreparation.model 0 1) (AddressedExecution.model 2 place)
    code services observations afterT.ports
      (.leaf (CheckedExecution.sourceContext {}) (.prepMagic .yState (.lit 0))) := by
  refine ⟨canonicalY, canonical_y_lookup, ?_⟩
  change Nonempty ((obsSecond.compose
    (carrierKraus (services .yState "LogicalAncilla" (1, 2)))).Equivalent
    ((carrierKraus canonicalY.carrier).compose obsFirst))
  rw [servicesY_kraus, canonical_y_kraus]
  exact ⟨second_diagram _⟩

theorem canonical_measurement :
    AtomCompatible (CanonicalPreparation.model 0 1) (AddressedExecution.model 2 place)
    code services observations afterY.ports (.leaf (CheckedExecution.sourceContext {})
      (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩)) := by
  refine ⟨[⟨.lit 0, .z, .anc⟩], [("LogicalAncilla", 1, 0, .z)], rfl, ?_, ?_, ?_⟩
  · decide
  · change ∀ i, obsSecond.operator i *
      (AddressedExecution.model 2 place).product code [("LogicalAncilla", 1, 0, .z)] =
        (CanonicalPreparation.model 0 1).product (CheckedExecution.sourceContext {})
          [⟨.lit 0, .z, .anc⟩] * obsSecond.operator i
    rw [canonical_z, physical_z]
    exact measurement_left
  · change ∀ i, (AddressedExecution.model 2 place).product code [("LogicalAncilla", 1, 0, .z)] *
      (obsSecond.operator i).conjTranspose = (obsSecond.operator i).conjTranspose *
        (CanonicalPreparation.model 0 1).product (CheckedExecution.sourceContext {})
        [⟨.lit 0, .z, .anc⟩]
    rw [canonical_z, physical_z]
    exact measurement_right

theorem canonical_compatible : PreparationObservedSimulation.Compatible
    (CanonicalPreparation.model 0 1) (AddressedExecution.model 2 place)
    code RepeatPreparation.target.mergedDecls services observations receipt.matched := by
  exact .seq (a := .leaf firstAtom) (b := .seq (.leaf secondAtom) (.leaf measurementAtom))
    (.leaf firstAtom canonical_first)
    (.seq (a := .leaf secondAtom) (b := .leaf measurementAtom)
      (.leaf secondAtom canonical_second) (.leaf measurementAtom canonical_measurement))

theorem projected_compatible : PreparationProjectedExecution.Compatible
    (AddressedExecution.checks code 2 place inventory) (CanonicalPreparation.model 0 1)
    (AddressedExecution.model 2 place) code RepeatPreparation.target.mergedDecls
    services observations receipt.matched :=
  PreparationProjectedExecution.compatible_of_original _ (CanonicalPreparation.model 0 1)
    (AddressedExecution.model 2 place) code RepeatPreparation.target.mergedDecls
    services observations canonical_compatible

noncomputable def physical : PhysicalPreparation.Evidence (logicalWidth := 1) receipt
    (CanonicalPreparation.model 0 1) services observations where
  compatible := projected_compatible
  servicesValid := services_valid
  servicesNormalized := PreparationPhysicalControls.services_normalized
  encoding := initialEncoding
  initialObservation := initialObservation
  finalObservation := (PreparationPhysicalControls.observations_trace finalCursor.ports).certificate
    _

noncomputable def evidence :
    CanonicalPreparationExecution.Evidence receipt 0 1 services observations where
  physical := physical
  sourceChecked := by decide
  input := ⟨by decide⟩
  codeEncoder := PreparationDeliveryControls.surfaceEncoder
  deliveryLayout := by
    intro species family band h
    change TargetExecution.Action.preparation species family band ∈
      [.preparation .tState "LogicalAncilla" (0, 1),
       .preparation .yState "LogicalAncilla" (1, 2), measurementAction] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · cases h
      exact PreparationDeliveryControls.first
    · cases h
      exact PreparationDeliveryControls.second
    · cases h
  output := FormalRV.Examples.CompilerExport.PreparationOutputControls.outputReceipt

/-- The actual source uses the canonical QPPM interpretation of anc[0], including reset.
All physical branch weights and every event on source-visible records are preserved. -/
theorem actual_canonical_repeated_preparation_correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : AddressedPauliMatrix.Density 1) :
    initialEncoding.matrix.conjTranspose * initialEncoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code ∧
    ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services))
        RepeatPreparation.target.gadgets 128 8 (CheckedExecution.targetContext {}) RepeatPreparation.target.body
        { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes } = .ok outputs ∧
      Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) RepeatPreparation.source.gadgets 8
        (CheckedExecution.sourceContext {}) body { quantum := ρ, records := initial } =
          .ok (outputs.map (observeState (observations finalCursor.ports) finalCursor.records
          initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace code 2 place inventory) outputs ∧
      (∀ state ∈ outputs, Matrix.trace ((observations finalCursor.ports).run state.quantum) =
        Matrix.trace state.quantum) ∧
      (∀ event : (CReg → Nat → Bool) → Bool,
        ExecutionObservation.eventWeight event
          (outputs.map (observeState (observations finalCursor.ports) finalCursor.records
          initial)) =
        ExecutionObservation.eventWeight event
          (outputs.map (ExecutionSimulation.observe finalCursor.records initial))) :=
  CanonicalPreparationExecution.Evidence.correct (logicalWidth := 1) (dataCapacity := 0)
    receipt services observations evidence initial outcomes ρ

#verify_clean canonical_t_lookup
#verify_clean canonical_y_lookup
#verify_clean canonical_t_kraus
#verify_clean canonical_y_kraus
#verify_clean canonical_z
#verify_clean canonical_first
#verify_clean canonical_second
#verify_clean canonical_measurement
#verify_clean canonical_compatible
#verify_clean projected_compatible
#verify_clean actual_canonical_repeated_preparation_correct

end FormalRV.CompilerArtifactTests.PreparationCanonicalControls


