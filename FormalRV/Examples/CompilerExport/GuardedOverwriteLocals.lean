import FormalRV.Examples.CompilerExport.GuardedOverwriteModel

/-! Checked local surgery and reset laws at the actual conditional overwrite's two ports. -/

namespace FormalRV.CompilerArtifactTests.GuardedOverwriteLocals

open FormalRV.QParamPPM FormalRV.Compile
open PreparationExecution ObservedPreparationExecution GuardedOverwriteModel

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

noncomputable def portObservation (ports : Ports) : Kraus (Fin 4) (Fin 2) :=
  observations ports.addressing
def measureSource : QParamPPMAST := .measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩

def firstMatched : PreparationMatch.Atom code GuardedOverwrite.target.mergedDecls c0.matching
    (.leaf ctx (.prepMagic .tState (.lit 0)))
    (.preparation .tState "LogicalAncilla" (0, 1)) c1.matching := .preparation (by decide)
def overwriteMatched : PreparationMatch.Atom code GuardedOverwrite.target.mergedDecls c2.matching
    (.leaf ctx (.prepMagic .yState (.lit 0)))
    (.preparation .yState "LogicalAncilla" (1, 2)) (finalCursor true).matching := .preparation (by decide)
def measurementMatched : PreparationMatch.Atom code GuardedOverwrite.target.mergedDecls c1.matching
    (.leaf ctx measureSource) measurement c2.matching :=
  .ordinary ((ExecutionMatch.checkAtom code GuardedOverwrite.target.mergedDecls c1.addressing
    c1.records (.leaf ctx measureSource) measurement).get (by decide)).property

theorem first_compatible : AtomCompatible (CanonicalPreparation.model 0 1)
    (AddressedExecution.model 2 place) code services portObservation c0.ports
      (.leaf ctx (.prepMagic .tState (.lit 0))) := by
  refine ⟨PreparationCanonicalControls.canonicalT, rfl, ?_⟩
  change Nonempty ((PreparationRebindControls.obsFirst.compose
      (carrierKraus (services .tState "LogicalAncilla" (0, 1)))).Equivalent
    ((carrierKraus PreparationCanonicalControls.canonicalT.carrier).compose
      PreparationRebindControls.obsFirst))
  rw [PreparationRebindControls.servicesT_kraus, PreparationCanonicalControls.canonical_t_kraus]
  exact ⟨PreparationRebindControls.first_diagram _⟩

theorem overwrite_compatible : AtomCompatible (CanonicalPreparation.model 0 1)
    (AddressedExecution.model 2 place) code services portObservation c2.ports
      (.leaf ctx (.prepMagic .yState (.lit 0))) := by
  refine ⟨PreparationCanonicalControls.canonicalY, rfl, ?_⟩
  change Nonempty ((PreparationRebindControls.obsSecond.compose
      (carrierKraus (services .yState "LogicalAncilla" (1, 2)))).Equivalent
    ((carrierKraus PreparationCanonicalControls.canonicalY.carrier).compose
      PreparationRebindControls.obsFirst))
  rw [PreparationRebindControls.servicesY_kraus, PreparationCanonicalControls.canonical_y_kraus]
  exact ⟨PreparationRebindControls.second_diagram _⟩

theorem physical_z : (AddressedExecution.model 2 place).product code
    [("LogicalAncilla", 0, 0, .z)] =
      SignedPauliMatrix.signedMatrix 2 ⟨.plus, [.I, .Z]⟩ := by
  change (1 : Matrix (Fin 4) (Fin 4) ℂ) *
    (AddressedExecution.model 2 place).factor code ("LogicalAncilla", 0, 0, .z) = _
  rw [Matrix.one_mul]
  exact AddressedExecution.model_factor_exact code 2 place _ ⟨.plus, [.Z]⟩ (by decide)

theorem measurement_left (old : Fin 2) : PreparationRebindControls.obsFirst.operator old *
    SignedPauliMatrix.signedMatrix 2 ⟨.plus, [.I, .Z]⟩ =
      PreparationRebindControls.kindMatrix .z * PreparationRebindControls.obsFirst.operator old := by
  have he : ExactCodeEncoder.exactSigned 2 ⟨.plus, [.I, .Z]⟩ =
      (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] :
        Matrix (Fin 4) (Fin 4) GaussianInt) := by decide +kernel
  have hm := congrArg (Matrix.map · GaussianInt.toComplex) he
  dsimp only at hm
  rw [ExactCodeEncoder.exactSigned_correct] at hm
  rw [hm]
  fin_cases old <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [PreparationRebindControls.obsFirst, PreparationRebindControls.kindMatrix,
      FormalRV.BQCode.Pauli.toMatrix, Matrix.mul_apply, Matrix.map_apply,
      Fin.sum_univ_succ, finProdFinEquiv]

theorem measurement_right (old : Fin 2) :
    SignedPauliMatrix.signedMatrix 2 ⟨.plus, [.I, .Z]⟩ *
      (PreparationRebindControls.obsFirst.operator old).conjTranspose =
        (PreparationRebindControls.obsFirst.operator old).conjTranspose *
          PreparationRebindControls.kindMatrix .z := by
  have h := congrArg Matrix.conjTranspose (measurement_left old)
  simpa [Matrix.conjTranspose_mul,
    SignedPauliMatrix.signedMatrix_hermitian 2 ⟨.plus, [.I, .Z]⟩ (Or.inl rfl),
    PreparationRebindControls.kindMatrix, SignedPauliMatrix.pauliBQ_hermitian] using h

theorem measurement_compatible : AtomCompatible (CanonicalPreparation.model 0 1)
    (AddressedExecution.model 2 place) code services portObservation c1.ports
      (.leaf ctx measureSource) := by
  refine ⟨[⟨.lit 0, .z, .anc⟩], [("LogicalAncilla", 0, 0, .z)], rfl, ?_, ?_, ?_⟩
  · decide
  · change ∀ i, PreparationRebindControls.obsFirst.operator i *
        (AddressedExecution.model 2 place).product code [("LogicalAncilla", 0, 0, .z)] =
      (CanonicalPreparation.model 0 1).product ctx [⟨.lit 0, .z, .anc⟩] *
        PreparationRebindControls.obsFirst.operator i
    rw [PreparationCanonicalControls.canonical_z, physical_z]
    exact measurement_left
  · change ∀ i, (AddressedExecution.model 2 place).product code [("LogicalAncilla", 0, 0, .z)] *
        (PreparationRebindControls.obsFirst.operator i).conjTranspose =
      (PreparationRebindControls.obsFirst.operator i).conjTranspose *
        (CanonicalPreparation.model 0 1).product ctx [⟨.lit 0, .z, .anc⟩]
    rw [PreparationCanonicalControls.canonical_z, physical_z]
    exact measurement_right

theorem measurement_checked : PreparationMatch.quantumCheck code 2 place inventory measurement = true :=
  by decide

theorem delivery_valid (target : TargetExecution.Action) :
    PreparationMatch.DeliveryLaws code 2 place inventory services target := by
  cases target <;> try trivial
  simp [PreparationMatch.DeliveryLaws, AddressedExecution.checks,
    AddressedPauliMatrix.parentPaulis, PreparationRebindControls.code, RepeatPreparation.target]

theorem local_correct (before after : GuardedPreparationCursor.Cursor)
    (program : QParamPPMAST) (target : TargetExecution.Action)
    (matched : PreparationMatch.Atom code GuardedOverwrite.target.mergedDecls before.matching
      (.leaf ctx program) target after.matching)
    (compatible : AtomCompatible (CanonicalPreparation.model 0 1) (AddressedExecution.model 2 place)
      code services portObservation before.ports (.leaf ctx program))
    (sourceChecked : CanonicalPreparation.check 0 1 (.leaf ctx program) = true)
    (targetChecked : PreparationMatch.quantumCheck code 2 place inventory target = true)
    (initial : CReg → Nat → Bool) (state : TargetExecution.State Density) :
    SourceExecution.run (CanonicalPreparation.sourceLeaf 0 1) (.leaf ctx program)
      (GuardedObservation.observe observations initial ⟨before, state⟩) =
        .ok ((physicalLeaf target state).map
          (fun physical ↦ GuardedObservation.observe observations initial ⟨after, physical⟩)) := by
  have h := PreparationObservedSimulation.atom_correct (CanonicalPreparation.model 0 1) code
    GuardedOverwrite.target.mergedDecls 2 place inventory services portObservation initial matched
    compatible targetChecked (delivery_valid target) state (global_space state.quantum)
  rw [CanonicalPreparation.check_sound 0 1 _ sourceChecked] at h
  simpa only [TargetExecution.run, List.flatMap_cons, List.flatMap_nil, List.singleton_append,
    List.flatMap_singleton', physicalLeaf, GuardedObservation.observe, portObservation] using h.1

#verify_clean firstMatched
#verify_clean overwriteMatched
#verify_clean measurementMatched
#verify_clean first_compatible
#verify_clean overwrite_compatible
#verify_clean physical_z
#verify_clean measurement_left
#verify_clean measurement_right
#verify_clean measurement_compatible
#verify_clean measurement_checked
#verify_clean delivery_valid
#verify_clean local_correct

end FormalRV.CompilerArtifactTests.GuardedOverwriteLocals
