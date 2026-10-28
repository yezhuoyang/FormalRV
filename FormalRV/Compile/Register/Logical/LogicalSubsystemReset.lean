import FormalRV.Compile.Register.Logical.LogicalSubsystemObservation
import FormalRV.Compile.Register.WireObservationChart

/-!
# Selected-wire reset independent of spectator ordering

This module proves that reset of the selected wires is independent of the ordering of the untouched
spectator wires: `independent` for two logical-subsystem certificates and `chart_independent` for wire
observation charts. This permits the delivery and source-observation proofs to use one common
completion.
-/

namespace FormalRV.Compile.LogicalSubsystemReset

open LogicalSubsystem PreparationExecution
open scoped Matrix BigOperators Kronecker

variable {active hidden : Nat} {ports : Fin active → Fin (active + hidden)}

theorem independent (c d : Certificate ports) (ψ : Fin (2 ^ active) → ℂ)
    (ρ : Matrix (Fin (2 ^ (active + hidden))) (Fin (2 ^ (active + hidden))) ℂ) :
    EncodedBlockReset.resetAlong c.split.symm ψ ρ =
      EncodedBlockReset.resetAlong d.split.symm ψ ρ := by
  ext i j
  obtain ⟨⟨h, a⟩, rfl⟩ := d.split.surjective i
  obtain ⟨⟨k, b⟩, rfl⟩ := d.split.surjective j
  simp only [EncodedBlockReset.resetAlong, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, deliver_eq_replace, replace, Matrix.kroneckerMap_apply,
    partialTrace, pureDensity]
  simp_rw [LogicalSubsystemObservation.split c d]
  simp

theorem chart_independent {source width : Nat} {H K : Type*}
    [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]
    {ports : Fin source → Fin width}
    (a : WireObservationChart.Certificate ports H) (b : WireObservationChart.Certificate ports K)
    (ψ : Fin (2 ^ source) → ℂ) (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    EncodedBlockReset.resetAlong a.index.symm ψ ρ =
      EncodedBlockReset.resetAlong b.index.symm ψ ρ := by
  ext i j
  obtain ⟨⟨h, l⟩, rfl⟩ := b.index.surjective i
  obtain ⟨⟨k, m⟩, rfl⟩ := b.index.surjective j
  simp only [EncodedBlockReset.resetAlong, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, deliver_eq_replace, replace, Matrix.kroneckerMap_apply,
    partialTrace, pureDensity]
  simp_rw [WireObservationChart.index b a]
  simp

#verify_clean chart_independent
#verify_clean independent

end FormalRV.Compile.LogicalSubsystemReset
