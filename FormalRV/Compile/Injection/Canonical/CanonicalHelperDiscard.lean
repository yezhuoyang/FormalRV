import FormalRV.Compile.Preparation.PreparedHelperTrace
import FormalRV.Compile.Injection.Canonical.CanonicalInjectionReset
import FormalRV.QParamSpecPPM.Semantics.LoweringComposition

/-!
# Helper discard for the canonical Y service

This module gives the exact helper observation for the canonical Y service: `forget` discards the helper alone
and retains every other source wire and its correlations, in the canonical partition order. `operator` and
`projector` move padded local operators and half projectors into that partition, `split_reset` shows that the
service channel, read in partition order, delivers the Y ket, and `readout` proves that projecting the freshly
prepared helper on either X outcome and then discarding it leaves half of the discarded input.
-/

namespace FormalRV.Compile.CanonicalHelperDiscard

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk PreparationExecution ObservedPreparationExecution
open scoped BigOperators Kronecker

variable {width : Nat}

noncomputable def forget (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Matrix (Fin c.spectators) (Fin c.spectators) ℂ :=
  partialTrace (ρ.submatrix c.partition.symm c.partition.symm)

theorem forget_smul (c : LogicalCarrier (Fin (2 ^ width)) .yState) (r : ℂ)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    forget c (r • ρ) = r • forget c ρ := by
  ext i j
  simp [forget, partialTrace, Finset.mul_sum]

theorem operator (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (pad_u width (width - (dataCapacity + destination) - 1) M).submatrix
        c.partition.symm c.partition.symm =
      (1 : Matrix (Fin c.spectators) (Fin c.spectators) ℂ) ⊗ₖ M := by
  unfold CanonicalPreparation.carrier at hc
  split at hc
  · rename_i bound
    cases Option.some.inj hc
    exact CanonicalPaddedOperator.partition_operator_at width (dataCapacity + destination) bound M
  · contradiction

theorem projector (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (outcome : Bool) :
    (projHalf (pad_u width (width - (dataCapacity + destination) - 1) σx) outcome).submatrix
        c.partition.symm c.partition.symm =
      (1 : Matrix (Fin c.spectators) (Fin c.spectators) ℂ) ⊗ₖ projHalf σx outcome := by
  rw [PreparedHelperTrace.projector_reindex,
    operator dataCapacity width destination c hc]
  exact PreparedHelperTrace.projector_tensor σx outcome

theorem split_reset (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    (c.carrier.targetChannel ρ).submatrix c.partition.symm c.partition.symm =
      deliver (ket .yState) (ρ.submatrix c.partition.symm c.partition.symm) := by
  rw [Carrier.targetChannel, LogicalCarrier.prepared]
  change ((deliver (ket .yState) (ρ.submatrix c.partition.symm c.partition.symm)).submatrix
    c.partition c.partition).submatrix c.partition.symm c.partition.symm = _
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
theorem readout (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (outcome : Bool) (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    forget c (conjBy
      (projHalf (pad_u width (width - (dataCapacity + destination) - 1) σx) outcome)
      (c.carrier.targetChannel ρ)) = (1 / 2 : ℂ) • forget c ρ := by
  simp only [forget, conjBy]
  rw [← Matrix.submatrix_mul_equiv _ _ c.partition.symm c.partition.symm c.partition.symm,
    ← Matrix.submatrix_mul_equiv _ _ c.partition.symm c.partition.symm c.partition.symm,
    ← Matrix.conjTranspose_submatrix]
  rw [projector dataCapacity width destination c hc, split_reset]
  exact PreparedHelperTrace.y_tensor_readout outcome
    (ρ.submatrix c.partition.symm c.partition.symm)

#verify_clean forget_smul
#verify_clean operator
#verify_clean projector
#verify_clean split_reset
#verify_clean readout

end FormalRV.Compile.CanonicalHelperDiscard
