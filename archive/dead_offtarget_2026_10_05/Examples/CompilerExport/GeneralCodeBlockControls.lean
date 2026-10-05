import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt
import FormalRV.Compile.CodeBlock.BlockEncodingDimension

/-! Uniform code-family, addressed-layout and entangled-branch controls. -/
namespace FormalRV.CompilerArtifactTests.GeneralCodeBlockControls

open FormalRV.Compile GeneralCodeEncoding
open BlockEncoding SignedPauliMatrix ExactCodeEncoder
open scoped Matrix Kronecker

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

theorem every_block_port (count : Nat) (port : Fin count) (kind : FormalRV.PPM.Prog.PKind) :
    ∃ p, CodeInterpretation.selectedLogical code kind 0 = some p ∧
      onPort (signedMatrix 5 p) count port * (repeated block count).matrix =
        (repeated block count).matrix *
          onPort (signedMatrix 1 (logicalWord 1 kind 0)) count port := by
  obtain ⟨p, hp, h⟩ := receipt.logical_action kind ⟨0, by decide⟩
  change signedMatrix 5 p * block.matrix =
    block.matrix * signedMatrix 1 (logicalWord 1 kind 0) at h
  exact ⟨p, hp, repeated_intertwines block _ _ h count port⟩

#verify_clean every_block_port

theorem every_block_codespace (count : Nat) (v : Space (Fin 32) count → ℂ) :
    (∃ logical, (repeated block count).matrix *ᵥ logical = v) ↔
      ∀ S ∈ (repeated block count).checks, S *ᵥ v = v :=
  repeated_complete block count v

#verify_clean every_block_codespace

theorem declared_family_dimension (count : Nat) :
    Module.finrank ℂ (codespace (repeated block count).checks) = 2 ^ count := by
  simpa using repeated_logical_dimension (n := 5) (k := 1) block count

#verify_clean declared_family_dimension

/-- The spectator certificate can contain other encoded blocks, not only unencoded wires. -/
theorem every_addressed_layout {k r : Nat}
    (spectators : BlockEncoding.Certificate (Fin (2 ^ k)) (Fin (2 ^ r)))
    (σ : Equiv.Perm (Fin (5 + k))) (kind : FormalRV.PPM.Prog.PKind) :
    ∃ p, CodeInterpretation.selectedLogical code kind 0 = some p ∧
      signedMatrix (5 + k)
          (AddressedPauliMatrix.ambient (5 + k) 5 (PlacedBlockEncoding.place 5 k σ) p) *
          (PlacedBlockEncoding.certificate (n := 5) (l := 1) block spectators σ).matrix =
        (PlacedBlockEncoding.certificate (n := 5) (l := 1) block spectators σ).matrix *
          SystemTensorEmbedding.embed 1 r (signedMatrix 1 (logicalWord 1 kind 0)) := by
  obtain ⟨p, hp, h⟩ := receipt.logical_action kind ⟨0, by decide⟩
  change signedMatrix 5 p * block.matrix =
    block.matrix * signedMatrix 1 (logicalWord 1 kind 0) at h
  exact ⟨p, hp, PlacedBlockEncoding.intertwines
    (n := 5) (k := k) (l := 1) (r := r) block spectators σ p _ h⟩

#verify_clean every_addressed_layout

theorem entangled_branch_weights (count : Nat) (port : Fin count)
    (kind : FormalRV.PPM.Prog.PKind) (b : Bool)
    (ρ : Matrix (Space (Fin 2) count) (Space (Fin 2) count) ℂ) :
    ∃ p, CodeInterpretation.selectedLogical code kind 0 = some p ∧
      Matrix.trace (FormalRV.PauliRotation.projHalf (onPort (signedMatrix 5 p) count port) b *
        EncodingIsometry.encodeDensity (repeated block count).matrix ρ *
        (FormalRV.PauliRotation.projHalf (onPort (signedMatrix 5 p) count port) b).conjTranspose) =
      Matrix.trace
        (FormalRV.PauliRotation.projHalf
            (onPort (signedMatrix 1 (logicalWord 1 kind 0)) count port) b * ρ *
          (FormalRV.PauliRotation.projHalf
            (onPort (signedMatrix 1 (logicalWord 1 kind 0)) count port) b).conjTranspose) := by
  obtain ⟨p, hp, h⟩ := every_block_port count port kind
  refine ⟨p, hp, ?_⟩
  rw [EncodingIsometry.measurement_transport _ _ _ h,
    EncodingIsometry.trace_encode _ (repeated_isometry block count)]

#verify_clean entangled_branch_weights

end FormalRV.CompilerArtifactTests.GeneralCodeBlockControls
