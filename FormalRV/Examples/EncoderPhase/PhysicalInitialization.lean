import FormalRV.Examples.EncoderPhase.PhysicalExecution
import FormalRV.Compile.Register.ResetComposition
import FormalRV.Compile.System.Physical.SystemResetCoverage

/-! The actual two-qubit carrier allocation and single check allocation initialize the entire
three-wire arena. Block reset composition proves this on every incoming matrix, including
entangled inputs, rather than assuming an initially clean physical machine. -/
namespace FormalRV.Examples.EncoderPhase.PhysicalInitialization

open Matrix FormalRV.Compile SystemPhysicalInstrument SystemPhysicalChannels
open PreparationExecution EncodedBlockReset
open scoped Kronecker

abbrev Bit := Fin 2

def chart : Fin 8 ≃ ((Bit × Bit) × Bit) :=
  (finProdFinEquiv : Fin 4 × Bit ≃ Fin 8).symm.trans
    ((Equiv.prodCongr (finProdFinEquiv : Bit × Bit ≃ Fin 4).symm (Equiv.refl Bit)).trans
      ResetComposition.first)

def joint := chart.trans (Equiv.prodAssoc Bit Bit Bit)
def last := joint.trans (Equiv.prodComm Bit (Bit × Bit))
def reversedPair := (Equiv.prodComm Bit Bit).trans (finProdFinEquiv : Bit × Bit ≃ Fin 4)

theorem first_partition : CanonicalPreparation.partition 3 0 1 (by omega) =
    (chart.trans ResetComposition.first).trans
      (Equiv.prodCongr (finProdFinEquiv : Bit × Bit ≃ Fin 4) (Equiv.refl Bit)) := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide +kernel

theorem second_partition : CanonicalPreparation.partition 3 1 1 (by omega) =
    chart.trans (Equiv.prodCongr (finProdFinEquiv : Bit × Bit ≃ Fin 4) (Equiv.refl Bit)) := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide +kernel

theorem last_partition : CanonicalPreparation.partition 3 2 1 (by omega) =
    last.trans (Equiv.prodCongr reversedPair (Equiv.refl Bit)) := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide +kernel

theorem reset_first (ρ : Matrix (Fin 8) (Fin 8) ℂ) : resetAt (0 : Fin 3) ρ =
    resetAlong (chart.trans ResetComposition.first) (EncoderZeroState.state 1) ρ := by
  rw [reset_partition]
  change resetAlong (CanonicalPreparation.partition 3 0 1 _) _ ρ = _
  rw [first_partition]
  exact SpectatorReset.reindex (chart.trans ResetComposition.first)
    (finProdFinEquiv : Bit × Bit ≃ Fin 4).symm (Equiv.refl Bit) _ ρ

theorem reset_second (ρ : Matrix (Fin 8) (Fin 8) ℂ) : resetAt (1 : Fin 3) ρ =
    resetAlong chart (EncoderZeroState.state 1) ρ := by
  rw [reset_partition]
  change resetAlong (CanonicalPreparation.partition 3 1 1 _) _ ρ = _
  rw [second_partition]
  exact SpectatorReset.reindex chart
    (finProdFinEquiv : Bit × Bit ≃ Fin 4).symm (Equiv.refl Bit) _ ρ

theorem reset_last (ρ : Matrix (Fin 8) (Fin 8) ℂ) : resetAt (2 : Fin 3) ρ =
    resetAlong last (EncoderZeroState.state 1) ρ := by
  rw [reset_partition]
  change resetAlong (CanonicalPreparation.partition 3 2 1 _) _ ρ = _
  rw [last_partition]
  exact SpectatorReset.reindex last reversedPair.symm (Equiv.refl Bit) _ ρ

theorem carrier_reset (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    resetWires [(0 : Fin 3), 1] ρ =
      resetAlong joint (ResetComposition.pair (EncoderZeroState.state 1)
        (EncoderZeroState.state 1)) ρ := by
  change resetAt (1 : Fin 3) (resetAt (0 : Fin 3) ρ) = _
  rw [reset_first, reset_second]
  exact ResetComposition.fuse_at chart _ _ ρ

theorem zero_density_chart :
    (pureDensity (ResetComposition.pair (EncoderZeroState.state 1) (EncoderZeroState.state 1)) ⊗ₖ
      pureDensity (EncoderZeroState.state 1)).submatrix last last =
        pureDensity (EncoderZeroState.state 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [last, joint, chart, ResetComposition.first, ResetComposition.pair,
      pureDensity, EncoderZeroState.state, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      finProdFinEquiv, Equiv.prodComm_apply, Prod.swap, Pi.single_apply, Fin.modNat, Fin.divNat]

/-- Exactly the state prepared by the actual two allocation instructions. -/
theorem arena_reset (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    resetWires [(2 : Fin 3)] (resetWires [(0 : Fin 3), 1] ρ) =
      Matrix.trace ρ • pureDensity (EncoderZeroState.state 3) := by
  exact SystemResetCoverage.checked [(0 : Fin 3), 1, 2] (by decide +kernel) ρ

#verify_clean first_partition
#verify_clean second_partition
#verify_clean last_partition
#verify_clean reset_first
#verify_clean reset_second
#verify_clean reset_last
#verify_clean carrier_reset
#verify_clean zero_density_chart
#verify_clean arena_reset

end FormalRV.Examples.EncoderPhase.PhysicalInitialization
