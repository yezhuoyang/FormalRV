import FormalRV.Compile.Injection.Canonical.CanonicalPaddedOperator

/-!
# Canonical T/Y reset Kraus terms and the preparation invariant

This module proves that every canonical T/Y reset Kraus term satisfies the preparation invariant used by the
injection algebra. `t_kraus` and `y_kraus` identify each Kraus term with a padded local `erase` operator,
`t_invariant` and `y_invariant` prove the invariant per term, and `t_channel` and `y_channel` state it for the
complete source service, the sum of these terms including the old-one term. No zero-state or separability
premise is imposed on the service's input.
-/

namespace FormalRV.Compile.CanonicalInjectionReset

open FormalRV.Framework FormalRV.QParamPPM
open CanonicalPaddedOperator PreparationExecution ObservedPreparationExecution
open scoped BigOperators

noncomputable def erase (old : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ if i = 0 ∧ j = old then 1 else 0

theorem column_erase (ψ : Fin 2 → ℂ) (old : Fin 2) :
    NamedInjectionPreparation.column ψ * erase old = reset ψ old := by
  ext i j
  simp [NamedInjectionPreparation.column, erase, reset, Matrix.mul_apply, Fin.sum_univ_two]

theorem local_invariant (ψ : Fin 2 → ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (h : A * NamedInjectionPreparation.column ψ = α • NamedInjectionPreparation.column ψ +
      β • (B * NamedInjectionPreparation.column ψ)) (old : Fin 2) :
    A * reset ψ old = α • reset ψ old + β • (B * reset ψ old) := by
  have he := congrArg (fun M ↦ M * erase old) h
  simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, column_erase] using! he

theorem padded_invariant (width wire : Nat) (ψ : Fin 2 → ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (h : A * NamedInjectionPreparation.column ψ = α • NamedInjectionPreparation.column ψ +
      β • (B * NamedInjectionPreparation.column ψ)) (old : Fin 2) :
    pad_u width wire A * pad_u width wire (reset ψ old) =
      α • pad_u width wire (reset ψ old) +
        β • (pad_u width wire B * pad_u width wire (reset ψ old)) := by
  rw [pad_u_mul_pad_u, local_invariant ψ A B α β h old, pad_u_add,
    pad_u_smul, pad_u_smul, pad_u_mul_pad_u]

theorem t_kraus (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (old : Fin 2) :
    c.carrier.kraus old = pad_u width (width - (dataCapacity + destination) - 1)
      (reset (ket .tState) old) := by
  unfold CanonicalPreparation.carrier at hc
  split at hc
  · cases Option.some.inj hc
    simp only [Carrier.kraus, LogicalCarrier.prepared]
    exact reset_operator width (dataCapacity + destination) (by assumption) (ket .tState) old
  · contradiction

theorem y_kraus (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (old : Fin 2) :
    c.carrier.kraus old = pad_u width (width - (dataCapacity + destination) - 1)
      (reset (ket .yState) old) := by
  unfold CanonicalPreparation.carrier at hc
  split at hc
  · cases Option.some.inj hc
    simp only [Carrier.kraus, LogicalCarrier.prepared]
    exact reset_operator width (dataCapacity + destination) (by assumption) (ket .yState) old
  · contradiction

theorem t_invariant (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (old : Fin 2) :
    pad_u width (width - (dataCapacity + destination) - 1) σx * c.carrier.kraus old =
      ((Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2) •
        c.carrier.kraus old +
      (2 * (Real.cos (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) * Complex.I) •
        (pad_u width (width - (dataCapacity + destination) - 1) σz * c.carrier.kraus old) := by
  rw [t_kraus dataCapacity width destination c hc old]
  exact padded_invariant _ _ _ _ _ _ _ NamedInjectionPreparation.t_invariant old

theorem y_invariant (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (old : Fin 2) :
    pad_u width (width - (dataCapacity + destination) - 1) σx * c.carrier.kraus old =
      Complex.I • (pad_u width (width - (dataCapacity + destination) - 1) σz *
        c.carrier.kraus old) := by
  rw [y_kraus dataCapacity width destination c hc old]
  have hy : σx * NamedInjectionPreparation.column (ket .yState) =
      (0 : ℂ) • NamedInjectionPreparation.column (ket .yState) +
        Complex.I • (σz * NamedInjectionPreparation.column (ket .yState)) := by
    simpa using! NamedInjectionPreparation.y_invariant
  simpa using! padded_invariant width (width - (dataCapacity + destination) - 1)
    (ket .yState) σx σz 0 Complex.I hy old

theorem t_channel (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    c.carrier.targetChannel ρ =
      ∑ old : Fin 2,
        let W := pad_u width (width - (dataCapacity + destination) - 1)
          (reset (ket .tState) old)
        W * ρ * W.conjTranspose := by
  rw [Carrier.target_eq_kraus]
  apply Finset.sum_congr rfl
  intro old _
  rw [t_kraus dataCapacity width destination c hc old]

theorem y_channel (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    c.carrier.targetChannel ρ =
      ∑ old : Fin 2,
        let W := pad_u width (width - (dataCapacity + destination) - 1)
          (reset (ket .yState) old)
        W * ρ * W.conjTranspose := by
  rw [Carrier.target_eq_kraus]
  apply Finset.sum_congr rfl
  intro old _
  rw [y_kraus dataCapacity width destination c hc old]

#verify_clean column_erase
#verify_clean local_invariant
#verify_clean padded_invariant
#verify_clean t_kraus
#verify_clean y_kraus
#verify_clean t_invariant
#verify_clean y_invariant
#verify_clean t_channel
#verify_clean y_channel

end FormalRV.Compile.CanonicalInjectionReset
