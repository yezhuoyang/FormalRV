import FormalRV.Compile.CodeBlock.LogicalEncoderSearch
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt

/-! A valid signed logical basis that plain stabilizer-projected seeds cannot encode. The
logical-orbit generator handles it and the actual non-CSS five-qubit declaration. -/
namespace FormalRV.CompilerArtifactTests.LogicalEncoderSearchControls

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open CertifiedCodeBlock LogicalEncoderSearch

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def negativeX : CodeBlock :=
  ⟨"NegativeLogicalX", 1, 1, 1, [],
    [{ negative := true, sites := [(0, .x)] }], [.uniform .z [0]], []⟩

theorem signed_logical_valid : CodeInterpretation.checkCode negativeX = true := by decide +kernel

/-- No seed permutation fixes the lost sign, at any proposed normalization. -/
theorem plain_seeds_cannot_encode (norm : Nat) :
    ∀ seeds : Fin 2 → Fin 2,
      logicalCheck negativeX (ExactMatrixCompleteness.projected negativeX norm seeds) = false := by
  change ∀ seeds : Fin 2 → Fin 2,
    logicalCheck negativeX (ExactMatrixCompleteness.projected negativeX 0 seeds) = false
  decide +kernel

theorem signed_logical_generated : (generate negativeX).isOk = true := by decide +kernel

def fiveQubitEncoding : ExactMatrixCompleteness.Certificate GeneralCodeEncoding.code where
  encoder := ⟨candidate GeneralCodeEncoding.code 0, by decide +kernel⟩
  stabilizers := by decide +kernel
  complete := by decide +kernel

def fiveQubitReceipt : Certificate GeneralCodeEncoding.code where
  checked := GeneralCodeBlockControls.receipt.checked
  rankWitness := GeneralCodeBlockControls.receipt.rankWitness
  rankValid := GeneralCodeBlockControls.receipt.rankValid
  rankCount := GeneralCodeBlockControls.receipt.rankCount
  encoding := fiveQubitEncoding
  logical := by decide +kernel

theorem five_qubit_fully_generated : (generate GeneralCodeEncoding.code).isOk = true :=
  generate_complete_of_receipt fiveQubitReceipt 0 rfl

theorem generated_amplitudes : (candidate GeneralCodeEncoding.code 0).amplitudes =
    (2 : GaussianInt) • GeneralCodeEncoding.witness.amplitudes := by decide +kernel

/-- The generated local block is exactly the encoding used by the existing raw-file theorem. -/
theorem generated_encoding_is_raw_encoding :
    fiveQubitReceipt.block.matrix = GeneralCodeEncoding.E := by
  have h64 : EncodingIsometry.normalization (Fin 64) = (1 / 8 : ℂ) := by
    norm_num [EncodingIsometry.normalization]
  have h16 : EncodingIsometry.normalization (Fin 16) = (1 / 4 : ℂ) := by
    norm_num [EncodingIsometry.normalization]
  change EncodingIsometry.normalization (Fin 64) •
      (candidate GeneralCodeEncoding.code 0).amplitudes.map GaussianInt.toComplex =
    EncodingIsometry.normalization (Fin 16) •
      GeneralCodeEncoding.witness.amplitudes.map GaussianInt.toComplex
  rw [h64, h16, generated_amplitudes]
  ext i j
  have htwo : GaussianInt.toComplex (2 : GaussianInt) = (2 : ℂ) := by
    norm_num [GaussianInt.toComplex, Zsqrtd.lift]
  simp [Matrix.map_apply, smul_eq_mul, htwo]
  ring

#verify_clean signed_logical_valid
#verify_clean plain_seeds_cannot_encode
#verify_clean signed_logical_generated
#verify_clean fiveQubitEncoding
#verify_clean fiveQubitReceipt
#verify_clean five_qubit_fully_generated
#verify_clean generated_amplitudes
#verify_clean generated_encoding_is_raw_encoding

end FormalRV.CompilerArtifactTests.LogicalEncoderSearchControls
