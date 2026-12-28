import FormalRV.Examples.CompilerExport.ArtifactFixtures
import FormalRV.Compile.Preparation.CheckedPreparationExecution
import FormalRV.Compile.Preparation.PreparationLayout
import FormalRV.Compile.Artifact.ArtifactText

/-! A real ancilla-only source overwrites the same logical port with T then Y, and measures
the new port. Finite selector diagrams account for the discarded first physical block. -/

namespace FormalRV.CompilerArtifactTests.PreparationRebindControls

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open FormalRV.Compile
open PreparationExecution ObservedPreparationExecution
open TranslationValidation (GroundFactor)
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def code : CodeBlock := RepeatPreparation.target.codes[0]'(by decide)

def place : AddressedPauliMatrix.Placement := fun address _ ↦ 1 - address.2
def inventory : List GroundFactor :=
  [("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def partition (first : Bool) : Fin 4 ≃ Fin 2 × Fin 2 :=
  if first then (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.trans (Equiv.prodComm _ _)
  else (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm

noncomputable abbrev obsFirst : Kraus (Fin 4) (Fin 2) :=
  ⟨2, fun old i j ↦ if j = finProdFinEquiv (i, old) then 1 else 0⟩

noncomputable abbrev obsSecond : Kraus (Fin 4) (Fin 2) :=
  ⟨2, fun old i j ↦ if j = finProdFinEquiv (old, i) then 1 else 0⟩

noncomputable abbrev physicalReset (first : Bool) (ψ : Fin 2 → ℂ) : Kraus (Fin 4) (Fin 4) :=
  ⟨2, fun old ↦ (resetKraus ψ old).submatrix (partition first) (partition first)⟩

noncomputable abbrev logicalReset (ψ : Fin 2 → ℂ) : Kraus (Fin 2) (Fin 2) :=
  ⟨2, fun old i j ↦ if j = old then ψ i else 0⟩

private theorem split_fin_table (i : Fin 4) :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i =
      (![ ((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × Fin 2) i := by
  fin_cases i <;> rfl

private abbrev swapIndex : Fin 4 ≃ Fin 4 where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem obsFirst_matrix (old : Fin 2) : obsFirst.operator old =
    if old = 0 then !![1, 0, 0, 0; 0, 0, 1, 0] else !![0, 1, 0, 0; 0, 0, 0, 1] := by
  fin_cases old <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

private theorem obsSecond_matrix (old : Fin 2) : obsSecond.operator old =
    if old = 0 then !![1, 0, 0, 0; 0, 1, 0, 0] else !![0, 0, 1, 0; 0, 0, 0, 1] := by
  fin_cases old <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

private theorem logicalReset_matrix (ψ : Fin 2 → ℂ) (old : Fin 2) : (logicalReset ψ).operator old =
    if old = 0 then !![ψ 0, 0; ψ 1, 0] else !![0, ψ 0; 0, ψ 1] := by
  fin_cases old <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

private theorem physicalReset_matrix (first : Bool) (ψ : Fin 2 → ℂ) (old : Fin 2) :
    (physicalReset first ψ).operator old =
      if first then
        if old = 0 then !![ψ 0, 0, 0, 0; 0, ψ 0, 0, 0; ψ 1, 0, 0, 0; 0, ψ 1, 0, 0]
        else !![0, 0, ψ 0, 0; 0, 0, 0, ψ 0; 0, 0, ψ 1, 0; 0, 0, 0, ψ 1]
      else
        if old = 0 then !![ψ 0, 0, 0, 0; ψ 1, 0, 0, 0; 0, 0, ψ 0, 0; 0, 0, ψ 1, 0]
        else !![0, ψ 0, 0, 0; 0, ψ 1, 0, 0; 0, 0, 0, ψ 0; 0, 0, 0, ψ 1] := by
  cases first <;> fin_cases old <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

noncomputable def first_diagram (ψ : Fin 2 → ℂ) :
    (obsFirst.compose (physicalReset true ψ)).Equivalent ((logicalReset ψ).compose obsFirst) where
  index := swapIndex
  exact := fun (i : Fin 4) ↦ by
    have entry (old fresh : Fin 2) :
        obsFirst.operator old * (physicalReset true ψ).operator fresh =
          (logicalReset ψ).operator fresh * obsFirst.operator old := by
      rw [obsFirst_matrix, physicalReset_matrix, logicalReset_matrix]
      fin_cases old <;> fin_cases fresh <;> ext j k <;> fin_cases j <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Kraus.compose, split_fin_table]
    fin_cases i
    · exact entry 0 0
    · exact entry 0 1
    · exact entry 1 0
    · exact entry 1 1

noncomputable def second_diagram (ψ : Fin 2 → ℂ) :
    (obsSecond.compose (physicalReset false ψ)).Equivalent ((logicalReset ψ).compose obsFirst) where
  index := Equiv.refl _
  exact := fun (i : Fin 4) ↦ by
    have entry (old fresh : Fin 2) :
        obsSecond.operator old * (physicalReset false ψ).operator fresh =
          (logicalReset ψ).operator old * obsFirst.operator fresh := by
      rw [obsSecond_matrix, physicalReset_matrix, logicalReset_matrix, obsFirst_matrix]
      fin_cases old <;> fin_cases fresh <;> ext j k <;> fin_cases j <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Kraus.compose, split_fin_table]
    fin_cases i
    · exact entry 0 0
    · exact entry 0 1
    · exact entry 1 0
    · exact entry 1 1

noncomputable def logicalT : LogicalCarrier (Fin 2) .tState :=
  ⟨1, (finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm⟩
noncomputable def logicalY : LogicalCarrier (Fin 2) .yState :=
  ⟨1, (finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm⟩

noncomputable def services : DeliveryModel (Fin 4)
  | .tState, _, band => ⟨2, 2, partition (band.1 == 0), (1 : Matrix (Fin 2) (Fin 2) ℂ)⟩
  | .yState, _, band => ⟨2, 2, partition (band.1 == 0), (1 : Matrix (Fin 2) (Fin 2) ℂ)⟩
  | .cczState, _, _ => ⟨1, 4, (finProdFinEquiv : Fin 1 × Fin 4 ≃ Fin 4).symm, 0⟩

noncomputable def observations (ports : Ports) : Kraus (Fin 4) (Fin 2) :=
  if ports.next ≤ 1 then obsFirst else obsSecond

noncomputable def kindMatrix : FormalRV.PPM.Prog.PKind → Matrix (Fin 2) (Fin 2) ℂ
  | .x => FormalRV.BQCode.Pauli.X.toMatrix
  | .y => FormalRV.BQCode.Pauli.Y.toMatrix
  | .z => FormalRV.BQCode.Pauli.Z.toMatrix

noncomputable def logical : LogicalModel (Fin 2) where
  product ctx factors := factors.foldl (fun M factor ↦
    if factor.reg == .anc && ctx.index factor.qubit == 0 then M * kindMatrix factor.kind else 0) 1
  preparation species destination := if destination = 0 then
    match species with
    | .tState => some logicalT
    | .yState => some logicalY
    | .cczState => none
    else none

/-- This source observable follows the actual source ancilla index and explicit Pauli syntax. -/
theorem source_z (ctx : Instrument.Context) :
    logical.product ctx [⟨.lit 0, .z, .anc⟩] = FormalRV.BQCode.Pauli.Z.toMatrix := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) * kindMatrix .z = kindMatrix .z
  exact Matrix.one_mul _

theorem logicalT_kraus : carrierKraus logicalT.carrier = logicalReset (ket .tState) := by
  unfold carrierKraus logicalReset
  congr 1
  funext old
  change (resetKraus logicalT.carrier.prepared old).submatrix logicalT.partition logicalT.partition = _
  rw [LogicalCarrier.prepared]
  ext i j
  fin_cases old <;> fin_cases i <;> fin_cases j <;> rfl

theorem logicalY_kraus : carrierKraus logicalY.carrier = logicalReset (ket .yState) := by
  unfold carrierKraus logicalReset
  congr 1
  funext old
  change (resetKraus logicalY.carrier.prepared old).submatrix logicalY.partition logicalY.partition = _
  rw [LogicalCarrier.prepared]
  ext i j
  fin_cases old <;> fin_cases i <;> fin_cases j <;> rfl

theorem servicesT_kraus : carrierKraus (services .tState "LogicalAncilla" (0, 1)) =
    physicalReset true (ket .tState) := by
  unfold carrierKraus physicalReset
  congr 1
  funext old
  change (resetKraus ((1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec _) old).submatrix _ _ = _
  erw [Matrix.one_mulVec]
  rfl

theorem servicesY_kraus : carrierKraus (services .yState "LogicalAncilla" (1, 2)) =
    physicalReset false (ket .yState) := by
  unfold carrierKraus physicalReset
  congr 1
  funext old
  change (resetKraus ((1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec _) old).submatrix _ _ = _
  erw [Matrix.one_mulVec]
  rfl

def body : QParamPPMAST :=
  .app (.prepMagic .tState (.lit 0))
    (.app (.prepMagic .yState (.lit 0)) (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩))

def before : PreparationMatch.Cursor := CheckedPreparationExecution.initialCursor {}
def afterT : PreparationMatch.Cursor := { before with ports := before.ports.bind .tState 0 }
def afterY : PreparationMatch.Cursor := { afterT with ports := afterT.ports.bind .yState 0 }

def instructions : List TargetExecution.Action :=
  (TargetExecution.expand RepeatPreparation.target.gadgets 128 8
    (CheckedExecution.targetContext {}) RepeatPreparation.target.body.spine).toOption.getD []

def finalCursor : PreparationMatch.Cursor :=
  { afterY with records := afterY.records.bind .c 0 (0, 2) }

def measurementAction : TargetExecution.Action := instructions[2]'(by decide)

def firstAtom : PreparationMatch.Atom code RepeatPreparation.target.mergedDecls before
    (.leaf (CheckedExecution.sourceContext {}) (.prepMagic .tState (.lit 0)))
    (.preparation .tState "LogicalAncilla" (0, 1)) afterT := .preparation (by decide)

def secondAtom : PreparationMatch.Atom code RepeatPreparation.target.mergedDecls afterT
    (.leaf (CheckedExecution.sourceContext {}) (.prepMagic .yState (.lit 0)))
    (.preparation .yState "LogicalAncilla" (1, 2)) afterY := .preparation (by decide)

def measurementAtom : PreparationMatch.Atom code RepeatPreparation.target.mergedDecls afterY
    (.leaf (CheckedExecution.sourceContext {}) (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩))
    measurementAction finalCursor :=
  .ordinary ((ExecutionMatch.checkAtom code RepeatPreparation.target.mergedDecls afterY.ports.addressing
    afterY.records (.leaf (CheckedExecution.sourceContext {})
      (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩)) measurementAction).get (by decide)).property

def fullDerivation : PreparationMatch.Derivation code RepeatPreparation.target.mergedDecls before
    (SourceExecution.expand RepeatPreparation.source.gadgets 8 (CheckedExecution.sourceContext {}) body)
    instructions finalCursor :=
  .seq (.leaf firstAtom) (.seq (.leaf secondAtom) (.leaf measurementAtom))

def rankWitness : CodeRankCertificate.Witness code where
  rank := 0
  basisIndex := Fin.elim0
  dual := Fin.elim0
  coefficients := fun _ ↦ Fin.elim0

def receipt : CheckedPreparationExecution.Certificate RepeatPreparation.source RepeatPreparation.target
    {} 2 place inventory 1000 8 128 where
  code := code
  codeDeclared := by decide
  rank := ⟨rankWitness, by decide⟩
  body := body
  sourceBody := by decide
  shape := by decide
  instructions := instructions
  expanded := rfl
  after := finalCursor
  matched := fullDerivation
  operators := by decide

theorem first_compatible : AtomCompatible logical (AddressedExecution.model 2 place) code services
    observations before.ports (.leaf (CheckedExecution.sourceContext {}) (.prepMagic .tState (.lit 0))) := by
  refine ⟨logicalT, rfl, ?_⟩
  change Nonempty ((obsFirst.compose (carrierKraus (services .tState "LogicalAncilla" (0, 1)))).Equivalent
    ((carrierKraus logicalT.carrier).compose obsFirst))
  rw [servicesT_kraus, logicalT_kraus]
  exact ⟨first_diagram _⟩

theorem second_compatible : AtomCompatible logical (AddressedExecution.model 2 place) code services
    observations afterT.ports (.leaf (CheckedExecution.sourceContext {}) (.prepMagic .yState (.lit 0))) := by
  refine ⟨logicalY, rfl, ?_⟩
  change Nonempty ((obsSecond.compose (carrierKraus (services .yState "LogicalAncilla" (1, 2)))).Equivalent
    ((carrierKraus logicalY.carrier).compose obsFirst))
  rw [servicesY_kraus, logicalY_kraus]
  exact ⟨second_diagram _⟩

theorem physical_z : (AddressedExecution.model 2 place).product code
    [("LogicalAncilla", 1, 0, .z)] =
      SignedPauliMatrix.signedMatrix 2 ⟨.plus, [.Z, .I]⟩ := by
  change (1 : Matrix (Fin 4) (Fin 4) ℂ) *
    (AddressedExecution.model 2 place).factor code ("LogicalAncilla", 1, 0, .z) = _
  rw [Matrix.one_mul]
  exact AddressedExecution.model_factor_exact code 2 place _ ⟨.plus, [.Z]⟩ (by decide)

theorem measurement_left (old : Fin 2) : obsSecond.operator old *
    SignedPauliMatrix.signedMatrix 2 ⟨.plus, [.Z, .I]⟩ =
      kindMatrix .z * obsSecond.operator old := by
  have he : ExactCodeEncoder.exactSigned 2 ⟨.plus, [.Z, .I]⟩ =
      (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] :
        Matrix (Fin 4) (Fin 4) GaussianInt) := by decide +kernel
  have hm := congrArg (Matrix.map · GaussianInt.toComplex) he
  beta_reduce at hm
  rw [ExactCodeEncoder.exactSigned_correct] at hm
  have hp : SignedPauliMatrix.signedMatrix 2 ⟨.plus, [.Z, .I]⟩ =
      (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] :
        Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.map_apply]
  rw [hp]
  have ho : obsSecond.operator (0 : Fin 2) =
      (!![1, 0, 0, 0; 0, 1, 0, 0] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hi : obsSecond.operator (1 : Fin 2) =
      (!![0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  fin_cases old
  · change obsSecond.operator 0 * _ = _ * obsSecond.operator 0
    rw [ho]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [kindMatrix, FormalRV.BQCode.Pauli.toMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  · change obsSecond.operator 1 * _ = _ * obsSecond.operator 1
    rw [hi]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [kindMatrix, FormalRV.BQCode.Pauli.toMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

theorem measurement_right (old : Fin 2) :
    SignedPauliMatrix.signedMatrix 2 ⟨.plus, [.Z, .I]⟩ * (obsSecond.operator old).conjTranspose =
      (obsSecond.operator old).conjTranspose * kindMatrix .z := by
  have h := congrArg Matrix.conjTranspose (measurement_left old)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    SignedPauliMatrix.signedMatrix_hermitian 2 ⟨.plus, [.Z, .I]⟩ (Or.inl rfl)] at h
  simpa [kindMatrix, PPM.Semantics.PPMDenote.pauli_conjTranspose] using h

theorem measurement_compatible : AtomCompatible logical (AddressedExecution.model 2 place) code services
    observations afterY.ports (.leaf (CheckedExecution.sourceContext {})
      (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩)) := by
  refine ⟨[⟨.lit 0, .z, .anc⟩], [("LogicalAncilla", 1, 0, .z)], rfl, ?_, ?_, ?_⟩
  · decide
  · change ∀ i, obsSecond.operator i *
      (AddressedExecution.model 2 place).product code [("LogicalAncilla", 1, 0, .z)] =
        (1 * kindMatrix .z) * obsSecond.operator i
    rw [Matrix.one_mul, physical_z]
    exact measurement_left
  · change ∀ i, (AddressedExecution.model 2 place).product code [("LogicalAncilla", 1, 0, .z)] *
      (obsSecond.operator i).conjTranspose = (obsSecond.operator i).conjTranspose * (1 * kindMatrix .z)
    rw [Matrix.one_mul, physical_z]
    exact measurement_right

theorem compatible : PreparationObservedSimulation.Compatible logical (AddressedExecution.model 2 place)
    receipt.code RepeatPreparation.target.mergedDecls services observations receipt.matched := by
  exact .seq (a := .leaf firstAtom) (b := .seq (.leaf secondAtom) (.leaf measurementAtom))
    (.leaf firstAtom first_compatible)
    (.seq (a := .leaf secondAtom) (b := .leaf measurementAtom)
      (.leaf secondAtom second_compatible) (.leaf measurementAtom measurement_compatible))

theorem services_valid : ∀ action ∈ receipt.instructions,
    PreparationMatch.DeliveryLaws receipt.code 2 place inventory services action := by
  intro action ha
  cases action <;> try trivial
  simp [PreparationMatch.DeliveryLaws, AddressedExecution.checks,
    AddressedPauliMatrix.parentPaulis, receipt, code, RepeatPreparation.target]
  -- the declared code has no stabilizer, so no check is left to respect
  intro _ _ _ _ hc
  exact (List.not_mem_nil hc).elim

abbrev initialWitness : ExecutionEncoding.Witness 2 1 where
  orbitCount := 1
  address pair := finProdFinEquiv (pair.2, (0 : Fin 2))
  logicalBase := fun _ ↦ 0

def initialEncoding : PreparationInitial.EncodingCertificate receipt.code 2 1 place inventory :=
  ⟨initialWitness, by decide⟩

theorem initial_operator (old : Fin 2) :
    obsFirst.operator old * initialEncoding.matrix =
      if old = 0 then 1 else 0 := by
  change obsFirst.operator old * EncodingIsometry.encoder initialWitness.address = _
  have he : EncodingIsometry.encoder initialWitness.address =
      (obsFirst.operator (0 : Fin 2)).conjTranspose := by
    simp only [EncodingIsometry.encoder, initialWitness, EncodingIsometry.normalization,
      Fintype.card_fin, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul,
      EncodingIsometry.orbitSum, Fintype.sum_unique]
    ext i j
    change (if i = finProdFinEquiv (j, (0 : Fin 2)) then (1 : ℂ) else 0) =
      star (if i = finProdFinEquiv (j, (0 : Fin 2)) then (1 : ℂ) else 0)
    split <;> simp_all
  rw [he]
  have h0 : obsFirst.operator (0 : Fin 2) = (!![1, 0, 0, 0; 0, 0, 1, 0] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h1 : obsFirst.operator (1 : Fin 2) = (!![0, 1, 0, 0; 0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  fin_cases old
  · change obsFirst.operator 0 * (obsFirst.operator 0).conjTranspose = _
    rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  · change obsFirst.operator 1 * (obsFirst.operator 0).conjTranspose = _
    rw [h1, h0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

noncomputable def initialObservation : PreparationInitial.Certificate
    (observations (CheckedPreparationExecution.initialCursor {}).ports) initialEncoding.matrix := by
  change PreparationInitial.Certificate obsFirst initialEncoding.matrix
  exact ⟨(0 : Fin 2), initial_operator⟩

set_option maxHeartbeats 500000 in
/-- No matrix, layout, normalization, code-range or channel-correctness premise is supplied:
all finite certificates above come from this actual emitted file. The input density is arbitrary. -/
theorem actual_repeated_preparation_correct (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : AddressedPauliMatrix.Density 1) :
    initialEncoding.matrix.conjTranspose * initialEncoding.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan receipt.code) + receipt.code.k = receipt.code.n ∧
    CodeRankCertificate.SignedConsistent receipt.code ∧
    ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model 2 place) receipt.code (delivery services))
        RepeatPreparation.target.gadgets 128 8 (CheckedExecution.targetContext {})
        RepeatPreparation.target.body
        { quantum := EncodingIsometry.encodeDensity initialEncoding.matrix ρ, outcomes := outcomes } = .ok outputs ∧
      Instrument.eval (sourceLeaf logical) RepeatPreparation.source.gadgets 8
        (CheckedExecution.sourceContext {}) receipt.body { quantum := ρ, records := initial } =
          .ok (outputs.map (observeState (observations receipt.after.ports) receipt.after.records initial)) ∧
      ExecutionSimulation.Valid (AddressedExecution.GlobalSpace receipt.code 2 place inventory) outputs :=
  receipt.encoded_correct (logicalWidth := 1) logical services observations compatible services_valid initialEncoding
    initialObservation initial outcomes ρ

#verify_clean first_diagram
#verify_clean second_diagram
#verify_clean logicalT_kraus
#verify_clean logicalY_kraus
#verify_clean servicesT_kraus
#verify_clean servicesY_kraus
#verify_clean source_z
#verify_clean first_compatible
#verify_clean second_compatible
#verify_clean physical_z
#verify_clean measurement_left
#verify_clean measurement_right
#verify_clean measurement_compatible
#verify_clean compatible
#verify_clean services_valid
#verify_clean initial_operator
#verify_clean actual_repeated_preparation_correct

end FormalRV.CompilerArtifactTests.PreparationRebindControls





