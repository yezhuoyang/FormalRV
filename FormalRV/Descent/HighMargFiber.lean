/-
  FormalRV.Descent.HighMargFiber
  ──────────────────────────────
  **THE LAST HOP OF (b4): THE DIVISION-FREE MARGINAL AS A FIBER SUM.**

  `BitRevCancel.highMarg m r w v = ∑ j, if kron_vec_high j = w then normSq (v j) else 0` was chosen
  division-free on purpose: `SQIRPort.prob_partial_meas` divides (`full_dim / m_dim`), which forces a
  `Fin` cast and the `2^(m+r)/2^m = 2^r` reindex for no mathematical gain.  The price is that
  `highMarg` must then be connected to the fiber form that `prob_partial_meas_basis_eq` produces.

  This file pays that price, and the payment is a genuine bijection rather than a cast:

      splitEquiv m r : Fin (2^m) × Fin (2^r) ≃ Fin (2^(m+r))

  built from the repo's own `kron_vec_high`/`kron_vec_low`/`kron_vec_combine` with
  `BitRevCancel.combine_high_low` as the round trip.  From it, `sum_split` splits any sum over the
  full register into the high/low double sum, and `sum_fiber_high` collapses an indicator on the high
  block to a sum over the low block alone.

  ## Why this is the right shape

  `ApproxTransfer.prob_partial_meas_basis_eq` states

      prob_partial_meas (basis_vector m_dim x.val) φ
        = ∑ y : Fin (full_dim / m_dim), normSq (φ (jointIdx h x y) 0)

  i.e. a fiber sum over the UNMEASURED register.  `highMarg_eq_fiber` puts `highMarg` in exactly that
  shape.  What still separates the two is only the index spelling: `jointIdx h x y` versus
  `kron_vec_combine x y` (equal values — both `x * K + y`) and the type `Fin (2^(m+r)/2^m)` versus
  `Fin (2^r)`.

  ## Honest scope

  * This is the FIBER form, not yet the `prob_partial_meas` identity.  What remains is the index
    spelling above: `finCongr` on `2^(m+r)/2^m = 2^r` (by `pow_add` + `Nat.mul_div_cancel_left`) plus
    `jointIdx = kron_vec_combine` on values.  No mathematics, only spelling.
  * `PPMSuccessFam.FamPhaseMarginalBridge` is therefore STILL NOT A THEOREM.  This file does not
    change that; it removes one of the two remaining spelling obstacles.
  * `splitEquiv` is a genuine `Equiv` — `left_inv`/`right_inv` are discharged from
    `kron_vec_high_combine`, `kron_vec_low_combine` and `combine_high_low`, so nothing here rests on
    a `cast`.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.BitRevCancel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.HighMargFiber

open FormalRV.Framework FormalRV.Descent

/-! ## §1. The high/low split is a bijection. -/

/-- **THE SPLIT EQUIVALENCE.**  `Fin (2^m) × Fin (2^r) ≃ Fin (2^(m+r))`, via the repo's own
`kron_vec_combine` / `kron_vec_high` / `kron_vec_low`.  Not a cast — a real `Equiv`. -/
def splitEquiv (m r : Nat) : Fin (2 ^ m) × Fin (2 ^ r) ≃ Fin (2 ^ (m + r)) where
  toFun p := kron_vec_combine p.1 p.2
  invFun j := (kron_vec_high (a := m) (b := r) j, kron_vec_low (a := m) (b := r) j)
  left_inv p := by simp only [kron_vec_high_combine, kron_vec_low_combine]
  right_inv j := FormalRV.Descent.BitRevCancel.combine_high_low j

/-- Summing over the full register = summing over the high/low product. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (m r : Nat) (F : Fin (2 ^ (m + r)) → M) :
    ∑ j : Fin (2 ^ (m + r)), F j
      = ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ r), F (kron_vec_combine a b) := by
  have h1 : ∑ p : Fin (2 ^ m) × Fin (2 ^ r), F (kron_vec_combine p.1 p.2)
      = ∑ j : Fin (2 ^ (m + r)), F j :=
    Fintype.sum_equiv (splitEquiv m r) _ _ (fun _ => rfl)
  rw [← h1, Fintype.sum_prod_type]

/-! ## §2. An indicator on the high block collapses to the low block. -/

/-- **★★★ THE FIBER SUM.**  This is the shape `ApproxTransfer.prob_partial_meas_basis_eq` produces —
a sum over the UNMEASURED register only. -/
theorem sum_fiber_high {M : Type*} [AddCommMonoid M] (m r : Nat) (x : Fin (2 ^ m))
    (F : Fin (2 ^ (m + r)) → M) :
    ∑ j : Fin (2 ^ (m + r)), (if kron_vec_high (a := m) (b := r) j = x then F j else 0)
      = ∑ y : Fin (2 ^ r), F (kron_vec_combine x y) := by
  calc ∑ j : Fin (2 ^ (m + r)), (if kron_vec_high (a := m) (b := r) j = x then F j else 0)
      = ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ r),
          (if a = x then F (kron_vec_combine a b) else 0) := by
        rw [sum_split m r (fun j => if kron_vec_high (a := m) (b := r) j = x then F j else 0)]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
          rw [kron_vec_high_combine]))
    _ = ∑ b : Fin (2 ^ r), F (kron_vec_combine x b) := by
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
          (fun a _ ha => by simp only [if_neg ha, Finset.sum_const_zero])]
        exact Finset.sum_congr rfl (fun b _ => by rw [if_pos rfl])

/-- **★★★ THE DIVISION-FREE MARGINAL IS A PLAIN FIBER SUM.**  `highMarg` in the exact shape
`prob_partial_meas_basis_eq` produces; what remains between them is index SPELLING only
(`jointIdx` vs `kron_vec_combine`, and `Fin (2^(m+r)/2^m)` vs `Fin (2^r)`). -/
theorem highMarg_eq_fiber (m r : Nat) (w : Fin (2 ^ m)) (v : Fin (2 ^ (m + r)) → ℂ) :
    FormalRV.Descent.BitRevCancel.highMarg m r w v
      = ∑ y : Fin (2 ^ r), Complex.normSq (v (kron_vec_combine w y)) :=
  sum_fiber_high m r w (fun j => Complex.normSq (v j))

/-- The (b4) cancellation, restated on the fiber form — the version a consumer of
`prob_partial_meas_basis_eq` can use directly. -/
theorem fiber_bitRevResidual (m r : Nat) (v : Fin (2 ^ (m + r)) → ℂ) (w : Fin (2 ^ m)) :
    (∑ y : Fin (2 ^ r),
        Complex.normSq (((FormalRV.Descent.WidthTransport.bitRevResidual m r).mulVec v)
          (kron_vec_combine w y)))
      = ∑ y : Fin (2 ^ r),
          Complex.normSq (v (kron_vec_combine (FormalRV.Descent.Dictionary.revFin m w) y)) := by
  rw [← highMarg_eq_fiber, ← highMarg_eq_fiber]
  exact FormalRV.Descent.BitRevCancel.highMarg_bitRevResidual m r v w

#verify_clean FormalRV.Descent.HighMargFiber.sum_split
#verify_clean FormalRV.Descent.HighMargFiber.sum_fiber_high
#verify_clean FormalRV.Descent.HighMargFiber.highMarg_eq_fiber
#verify_clean FormalRV.Descent.HighMargFiber.fiber_bitRevResidual

end FormalRV.Descent.HighMargFiber
