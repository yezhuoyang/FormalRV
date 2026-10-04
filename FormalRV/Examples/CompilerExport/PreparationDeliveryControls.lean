import FormalRV.Examples.CompilerExport.PreparationRebindControls
import FormalRV.Compile.Preparation.PreparationDeliveryLayout
import FormalRV.Compile.Code.FastCodeEncoder

/-! The actual delivery services select the emitted virtual block and its checked encoder. -/

namespace FormalRV.CompilerArtifactTests.PreparationDeliveryControls

open FormalRV.Compile
open FormalRV.QParamPPM
open PreparationExecution PreparationRebindControls

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev surfaceOrbit : ExactCodeEncoder.Witness code where
  orbitCount := 1
  address sl := sl.2

def surfaceEncoder : ExactCodeEncoder.Certificate code :=
  ⟨surfaceOrbit, by
    apply FastCodeEncoder.check_sound
    decide +kernel⟩

theorem surface_matrix : surfaceEncoder.matrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change EncodingIsometry.encoder surfaceOrbit.address = _
  simp only [EncodingIsometry.encoder, surfaceOrbit, EncodingIsometry.normalization,
    Fintype.card_fin, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul,
    EncodingIsometry.orbitSum, Fintype.sum_unique]
  rfl

theorem surface_port (hk : 0 < code.k) :
    CanonicalDelivery.onePort surfaceEncoder hk = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold CanonicalDelivery.onePort PreparationStates.portEncoder
  rw [surface_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def first : PreparationDeliveryLayout.Certificate code 2 place inventory
    .tState "LogicalAncilla" (0, 1) (services .tState "LogicalAncilla" (0, 1)) surfaceEncoder where
  accepted := by decide
  logical := by decide
  physical := rfl
  encoder_eq := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (CanonicalDelivery.onePort surfaceEncoder (by decide)).submatrix (finCongr rfl) id
    rw [surface_port]
    rfl
  port_bits := by intro i; fin_cases i <;> rfl
  spectator_bits := by intro i; fin_cases i <;> rfl

noncomputable def second : PreparationDeliveryLayout.Certificate code 2 place inventory
    .yState "LogicalAncilla" (1, 2) (services .yState "LogicalAncilla" (1, 2)) surfaceEncoder where
  accepted := by decide
  logical := by decide
  physical := rfl
  encoder_eq := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (CanonicalDelivery.onePort surfaceEncoder (by decide)).submatrix (finCongr rfl) id
    rw [surface_port]
    rfl
  port_bits := by intro i; fin_cases i <;> rfl
  spectator_bits := by intro i; fin_cases i <;> rfl

/-- Agreeing quantum formulas cannot redirect the first delivery to the second emitted band. -/
theorem wrong_band_refused : ¬ Nonempty
    (PreparationDeliveryLayout.Certificate code 2 place inventory .tState "LogicalAncilla" (1, 2)
      (services .tState "LogicalAncilla" (0, 1)) surfaceEncoder) := by
  rintro ⟨c⟩
  have bad := c.port_bits (2 : Fin 4)
  change (1 : Nat) = 0 at bad
  omega

noncomputable def changedSpectator : Carrier (Fin 4) .tState :=
  { services .tState "LogicalAncilla" (0, 1) with
    partition := (Equiv.swap (0 : Fin 4) 1).trans
      (services .tState "LogicalAncilla" (0, 1)).partition }

/-- A reversible permutation of discarded states is still refused as a false address witness. -/
theorem wrong_spectator_refused : ¬ Nonempty
    (PreparationDeliveryLayout.Certificate code 2 place inventory .tState "LogicalAncilla" (0, 1)
      changedSpectator surfaceEncoder) := by
  rintro ⟨c⟩
  have bad := c.spectator_bits (0 : Fin 4)
  change (((services .tState "LogicalAncilla" (0, 1)).partition
    ((Equiv.swap (0 : Fin 4) 1) 0)).1).val = _ at bad
  rw [Equiv.swap_apply_left] at bad
  change (1 : Nat) = 0 at bad
  omega

#verify_clean surface_matrix
#verify_clean surface_port
#verify_clean first
#verify_clean second
#verify_clean wrong_band_refused
#verify_clean wrong_spectator_refused

end FormalRV.CompilerArtifactTests.PreparationDeliveryControls
