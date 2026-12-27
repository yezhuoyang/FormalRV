import FormalRV.Compile.Register.CanonicalPreparationChart
import FormalRV.Compile.Injection.NamedInjectionPreparation
import FormalRV.Core.PadAction.PadActionGateEntry.EntryFormulaAndBasisAction

/-!
# Canonical reset partition versus padded circuit operators

This module proves that the canonical source reset partition and the padded circuit operators `pad_u` have the
same numeric basis after reversing the wire index. `pad_index` and `pad_entries` compare indices and entries,
`partition_operator` and `partition_operator_at` move a padded operator into the partition, and
`reset_operator` does the same for a reset Kraus term `reset`. The identities hold for arbitrary local
matrices, so they apply to every reset Kraus term and to entangled spectator inputs.
-/

namespace FormalRV.Compile.CanonicalPaddedOperator

open FormalRV.Framework CanonicalPreparationChart
open scoped Kronecker BigOperators

theorem pad_index (start extra : Nat) (high : Fin (2 ^ extra)) (low : Fin (2 ^ start))
    (port : Fin 2) :
    index start 1 extra ((high, low), port) =
      padEquiv (start + 1 + extra) extra (by omega)
        ((high, port), low.cast (by congr 1; omega)) := by
  apply Fin.ext
  simp [index, SystemTensorEmbedding.paddingIndex, padEquiv, finProdFinEquiv_apply_val,
    pow_add]
  ring

theorem pad_entries (start extra : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (high high' : Fin (2 ^ extra)) (low low' : Fin (2 ^ start)) (port port' : Fin 2) :
    pad_u (start + 1 + extra) extra M
        (index start 1 extra ((high, low), port))
        (index start 1 extra ((high', low'), port')) =
      (if (high, low) = (high', low') then (1 : ℂ) else 0) * M port port' := by
  rw [pad_index, pad_index, pad_u_apply_reindex]
  by_cases hh : high = high' <;> by_cases hl : low = low' <;> simp [hh, hl]

theorem partition_operator (start extra : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (pad_u (start + 1 + extra) extra M).submatrix
        (CanonicalPreparation.partition (start + 1 + extra) start 1 (by omega)).symm
        (CanonicalPreparation.partition (start + 1 + extra) start 1 (by omega)).symm =
      (1 : Matrix (Fin (2 ^ (start + 1 + extra - start - 1) * 2 ^ start))
        (Fin (2 ^ (start + 1 + extra - start - 1) * 2 ^ start)) ℂ) ⊗ₖ M := by
  ext ⟨h, p⟩ ⟨k, q⟩
  obtain ⟨h, rfl⟩ := (hidden start 1 extra).surjective h
  obtain ⟨k, rfl⟩ := (hidden start 1 extra).surjective k
  simp only [Matrix.submatrix_apply, canonical_index, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.apply_eq_iff_eq]
  exact pad_entries start extra M h.1 k.1 h.2 k.2 p q

theorem partition_operator_at (width start : Nat) (bounds : start + 1 ≤ width)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (pad_u width (width - start - 1) M).submatrix
        (CanonicalPreparation.partition width start 1 bounds).symm
        (CanonicalPreparation.partition width start 1 bounds).symm =
      (1 : Matrix (Fin (2 ^ (width - start - 1) * 2 ^ start))
        (Fin (2 ^ (width - start - 1) * 2 ^ start)) ℂ) ⊗ₖ M := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bounds
  have he : start + 1 + extra - start - 1 = extra := by omega
  simpa only [he] using! partition_operator start extra M

noncomputable def reset (ψ : Fin 2 → ℂ) (old : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ if j = old then ψ i else 0

theorem reset_operator (width start : Nat) (bounds : start + 1 ≤ width)
    (ψ : Fin 2 → ℂ) (old : Fin 2) :
    (PreparationExecution.resetKraus ψ old).submatrix
        (CanonicalPreparation.partition width start 1 bounds)
        (CanonicalPreparation.partition width start 1 bounds) =
      pad_u width (width - start - 1) (reset ψ old) := by
  have he := partition_operator_at width start bounds (reset ψ old)
  ext i j
  have hi := congrFun (congrFun he (CanonicalPreparation.partition width start 1 bounds i))
    (CanonicalPreparation.partition width start 1 bounds j)
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hi
  rw [hi]
  simp only [Matrix.submatrix_apply, PreparationExecution.resetKraus,
    Matrix.kroneckerMap_apply, Matrix.one_apply, reset]
  split <;> split <;> simp_all

#verify_clean pad_index
#verify_clean pad_entries
#verify_clean partition_operator
#verify_clean partition_operator_at
#verify_clean reset_operator

end FormalRV.Compile.CanonicalPaddedOperator
