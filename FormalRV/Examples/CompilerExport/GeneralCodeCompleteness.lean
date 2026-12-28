import FormalRV.Compile.CodeBlock.ExactMatrixCompleteness
import FormalRV.Examples.CompilerExport.GeneralCodeEncoding

/-! The signed encoder fills the whole declared non-CSS codespace. -/
namespace FormalRV.CompilerArtifactTests.GeneralCodeCompleteness

open FormalRV.Compile
open GeneralCodeEncoding
open scoped Matrix

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The displayed signed table is computed from the actual declared generators. -/
theorem generated_from_declaration :
    ExactMatrixCompleteness.projected code 16 ![0, 31] = witness := by
  -- `id` states the table at `Matrix (Fin 32) (Fin 2) GaussianInt`, where equality is decided
  have h : @id (Matrix (Fin 32) (Fin 2) GaussianInt)
      (ExactMatrixCompleteness.projected code 16 ![0, 31]).amplitudes = witness.amplitudes := by
    decide +kernel
  exact congrArg (ExactMatrixEncoder.Witness.mk 16) h

theorem projector_checked : ExactMatrixCompleteness.check code witness = true := by
  decide +kernel

def complete : ExactMatrixCompleteness.Certificate code where
  encoder := encoder
  stabilizers := by decide +kernel
  complete := projector_checked

theorem full_codespace (v : Fin 32 → ℂ) :
    (∃ logical, E *ᵥ logical = v) ↔ EncodingCompleteness.Codespace code v :=
  complete.range_iff v

theorem all_supported_operators (ρ : Matrix (Fin 32) (Fin 32) ℂ)
    (h : ∀ op ∈ code.stabs,
      SignedPauliMatrix.signedMatrix 5 (CodeInterpretation.denseOper 5 op) * ρ = ρ ∧
      ρ * (SignedPauliMatrix.signedMatrix 5
        (CodeInterpretation.denseOper 5 op)).conjTranspose = ρ) :
    EncodingIsometry.encodeDensity E (E.conjTranspose * ρ * E) = ρ := complete.reconstruct ρ h

#verify_clean generated_from_declaration
#verify_clean projector_checked
#verify_clean complete
#verify_clean full_codespace
#verify_clean all_supported_operators

end FormalRV.CompilerArtifactTests.GeneralCodeCompleteness
