import FormalRV.Compile.CodeBlock.ExactMatrixEncoder
import FormalRV.Compile.Execution.CanonicalSourceExecution
import FormalRV.Examples.CompilerExport.GeneralCodeControls

/-! Exact signed amplitudes for the actual source-declared five-qubit code. -/
namespace FormalRV.CompilerArtifactTests.GeneralCodeEncoding

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open TranslationValidation (GroundFactor)
open ExactCodeEncoder SignedPauliMatrix EncodingIsometry

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev code : CodeBlock := CodeInterpretation.fiveQubit
def place : AddressedPauliMatrix.Placement := fun _ index ↦ index
def inventory : List GroundFactor := [("LogicData", 0, 0, .z)]

/-- Integer columns for |0L> and |1L>; the Gram certificate establishes normalization by 4.
The second column is the bitwise complement of the first, as required by the declared XXXXX. -/
def witness : ExactMatrixEncoder.Witness (Fin 32) (Fin 2) where
  normSquared := 16
  amplitudes := !![1, 0; 0, -1; 0, -1; -1, 0; 0, -1; 1, 0; -1, 0; 0, -1;
    0, -1; 1, 0; 1, 0; 0, 1; -1, 0; 0, 1; 0, -1; -1, 0;
    0, -1; -1, 0; 1, 0; 0, -1; 1, 0; 0, 1; 0, 1; -1, 0;
    -1, 0; 0, -1; 0, 1; -1, 0; 0, -1; -1, 0; -1, 0; 0, 1]

theorem gram_checked : ExactMatrixEncoder.check witness = true := by decide +kernel
def encoder : ExactMatrixEncoder.Certificate (Fin 32) (Fin 2) := ⟨witness, gram_checked⟩
noncomputable abbrev E := encoder.matrix

/-- This old witness type is used only for its logical numbering fields. Its orbit is empty
and is never used as an encoder; the signed matrix above is the only physical encoding. -/
def numbering : ExecutionEncoding.Witness 5 1 where
  orbitCount := 0
  address := fun pair ↦ Fin.elim0 pair.1
  logicalBase := fun _ ↦ 0

noncomputable abbrev logical := ExecutionEncoding.logicalModel numbering

theorem layout_checked :
    AddressedPauliMatrix.layoutValid 5 code.n place inventory = true := by decide

theorem parents_checked : ∀ p ∈ AddressedPauliMatrix.parentPaulis code 5 place inventory,
    exactSigned 5 p * witness.amplitudes = witness.amplitudes ∧
      witness.amplitudes.conjTranspose * exactSigned 5 p = witness.amplitudes.conjTranspose := by
  decide +kernel

theorem logical_checked : ∀ kind : FormalRV.PPM.Prog.PKind,
    ExecutionEncoding.exactProduct code 5 place [("LogicData", 0, 0, kind)] * witness.amplitudes =
      witness.amplitudes * exactSigned 1 (logicalWord 1 kind 0) ∧
    witness.amplitudes.conjTranspose *
        ExecutionEncoding.exactProduct code 5 place [("LogicData", 0, 0, kind)] =
      exactSigned 1 (logicalWord 1 kind 0) * witness.amplitudes.conjTranspose := by
  intro kind
  simp only [ExecutionEncoding.exactProduct, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one]
  cases kind <;> decide +kernel

theorem product_compatible (kind : FormalRV.PPM.Prog.PKind) :
    (AddressedExecution.model 5 place).product code [("LogicData", 0, 0, kind)] * E =
        E * logical.product code [("LogicData", 0, 0, kind)] ∧
    E.conjTranspose * (AddressedExecution.model 5 place).product code [("LogicData", 0, 0, kind)] =
        logical.product code [("LogicData", 0, 0, kind)] * E.conjTranspose := by
  have hl := ExactMatrixEncoder.intertwines witness _ _ (logical_checked kind).1
  have hr := ExactMatrixEncoder.intertwines_right witness _ _ (logical_checked kind).2
  rw [ExecutionEncoding.exactProduct_correct, exactSigned_correct] at hl hr
  simpa [logical, ExecutionEncoding.logicalModel, TranslationValidation.OperatorModel.product,
    ExecutionEncoding.Witness.logicalWire, numbering] using! And.intro hl hr

theorem codespace (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    AddressedExecution.GlobalSpace code 5 place inventory (encodeDensity E ρ) := by
  intro S hS
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
  have hl := ExactMatrixEncoder.fixed witness _ (parents_checked p hp).1
  have hr := ExactMatrixEncoder.fixed_right witness _ (parents_checked p hp).2
  rw [exactSigned_correct] at hl hr
  change E.conjTranspose * signedMatrix 5 p = E.conjTranspose at hr
  constructor
  · exact encoded_fixed _ _ hl ρ
  · simp only [encodeDensity, Matrix.mul_assoc, hr]

def sourceBody := GeneralCode.source.progBody.getD .nop

theorem source_compatible : EncodingSimulation.Compatible
    (EncodingSimulation.ProductCompatible logical (AddressedExecution.model 5 place)
      code (CheckedExecution.addressing {}) E)
    (SourceExecution.expand GeneralCode.source.gadgets 8 (CheckedExecution.sourceContext {})
      sourceBody) := by
  constructor
  · exact product_compatible .z
  · exact product_compatible .x

theorem source_canonical :
    CanonicalSourceExecution.check code (CheckedExecution.addressing {}) numbering 1
      (SourceExecution.expand GeneralCode.source.gadgets 8 (CheckedExecution.sourceContext {})
        sourceBody) = true := by decide

/-- Isometry alone cannot detect discarded relative signs: this invalid candidate has the
right norm and logical dimension, but does not stabilize the declared code. -/
def unsignedWitness : ExactMatrixEncoder.Witness (Fin 32) (Fin 2) :=
  { witness with amplitudes := fun i j ↦ if witness.amplitudes i j = 0 then 0 else 1 }

theorem unsigned_isometry_passes : ExactMatrixEncoder.check unsignedWitness = true := by
  decide +kernel

theorem unsigned_stabilizers_fail :
    ¬ (∀ p ∈ AddressedPauliMatrix.parentPaulis code 5 place inventory,
      exactSigned 5 p * unsignedWitness.amplitudes = unsignedWitness.amplitudes) := by
  decide +kernel

#verify_clean gram_checked
#verify_clean encoder
#verify_clean layout_checked
#verify_clean parents_checked
#verify_clean logical_checked
#verify_clean product_compatible
#verify_clean codespace
#verify_clean source_compatible
#verify_clean source_canonical
#verify_clean unsigned_isometry_passes
#verify_clean unsigned_stabilizers_fail

end FormalRV.CompilerArtifactTests.GeneralCodeEncoding
