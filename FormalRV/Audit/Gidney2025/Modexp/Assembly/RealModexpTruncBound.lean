/-
  Audit . gidney-2025 . M2e -- the Delta_N TRUNCATION EPS-BOUND (fold Vtilde  ->  exact CRT).
  ---------------------------------------------------------------------------------------------
  This file closes the LAST number-theory piece of "why the RealModexp per-prime fold factors":
  it bounds the TRUNCATION DEVIATION between the circuit's truncated running accumulate `Vtilde`
  (per-prime fold, RealModexpPerPrimeReduced/PerPrimeFold: drop the low `t` bits after each add)
  and R4's EXACT (untruncated) CRT double-sum accumulate (RealModexpCRT.lean,
  `crt_reconstruction_modexp_bitwise`).

  The paper (Gidney 2025, 2505.15917/source/main.tex eq:modevbound, eq:deviated-sum) bounds the
  normalised modular deviation of the truncated residue sum by

        Delta_N / N   <=   |P| * ell * 2^{-f}          (f = len N - t)

  over the `|P| * ell` truncated additions of the loop4 double sum `sum_j sum_{k<ell}`.

  ## REUSE (per the REUSE & MODULARITY gate -- NO hand-rolled deviation ledger)
  The generic truncated-accumulate deviation engine is already proven, axiom-clean, in
    * `FormalRV.CFS.modDev`                    (ModularDeviation.lean)      -- the Delta_N metric
    * `FormalRV.CFS.exactAcc` / `apprAcc`      (TruncatedAccumulation.lean) -- exact vs `>>t <<t` accs
    * `FormalRV.CFS.modDev_truncAcc`           (TruncatedAccumulation.lean) -- Delta_N <= A * 2^t
    * `FormalRV.CFS.modDev_truncAcc_normalized`(TruncatedAccumulation.lean) -- Delta_N/N <= A * 2^{-f}
  This file does NOT re-derive any of that.  It INSTANTIATES the generic bound at the loop4 CRT
  accumulate: `A = numPrimes * ell` terms, per-term summand `crtTerm p V ell = r_{j,k} * (u_j << k)`
  (the SAME summand R4's `crt_reconstruction_modexp_bitwise` sums), and welds the exact accumulate
  `exactAcc (crtTerm ..)` to R4's double sum via a generic flatten lemma.

  NEW GENERIC (reusable) helpers stated at the most general level their proofs support:
    * `exactAcc_eq_sum_range` -- `exactAcc s A = sum_{i<A} s i` (any summand `s`, any `A`).
    * `sum_range_mul_eq_sum_sigma` reuse via `Finset.sum_sigma'` / `Finset.range` bijection.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only comments.
-/
import FormalRV.Shor.CFS.TruncatedAccumulation
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpCRT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpTruncBound

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpCRT

/-! ## 0. Generic (reusable) bridge: the exact accumulator IS the range sum. -/

/-- **GENERIC, reusable**: the exact running accumulator `exactAcc s A` (used by the CFS
    truncation engine) is exactly the range sum `sum_{i<A} s i`, for ANY summand `s` and ANY `A`.
    This is the value-level bridge between the accumulator-order deviation model (`exactAcc`) and
    a Finset sum. -/
theorem exactAcc_eq_sum_range (s : ℕ → ℕ) : ∀ A,
    exactAcc s A = ∑ i ∈ Finset.range A, s i
  | 0 => by simp [exactAcc]
  | A + 1 => by
      rw [exactAcc, Finset.sum_range_succ, exactAcc_eq_sum_range s A]

/-! ## 1. The Delta_N TRUNCATION BOUND at the loop4 CRT accumulate.

    We instantiate the GENERIC CFS engine at the loop4 double-sum accumulate.  The generic
    `modDev_truncAcc` / `modDev_truncAcc_normalized` take ANY summand `s : Nat -> Nat` and bound the
    modular deviation of the `>>t <<t`-truncated running accumulate `apprAcc s t A` from the exact
    accumulate `exactAcc s A` by `A * 2^t` (resp. normalised `A / 2^f` under `2^(t+f) <= N`).

    For the loop4 fold, `A = numPrimes * ell` (one truncated add per `(j,k)` pair), and the summand
    `s` is the per-term CRT contribution `r_{j,k} * (u_j << k)` (see section 2 for its R4 identity).
    The bound is stated for a GENERAL summand `s`, then specialised. -/

/-- **THE Delta_N TRUNCATION BOUND (integer form).**  For the loop4 CRT accumulate over
    `A = numPrimes * ell` truncated additions (per-term truncation to `t` bits), the modular
    deviation between the EXACT accumulate `exactAcc s A` and the truncated circuit accumulate
    `apprAcc s t A = Vtilde` is at most `Delta_N = numPrimes * ell * 2^t`.  A direct instantiation
    of the REUSED generic `modDev_truncAcc` at `A := numPrimes * ell`. -/
theorem deltaN_trunc_bound (N : ℕ) (hN : 0 < N) (s : ℕ → ℕ) (t numPrimes ℓ : ℕ) :
    modDev N (exactAcc s (numPrimes * ℓ)) (apprAcc s t (numPrimes * ℓ))
      ≤ numPrimes * ℓ * 2 ^ t :=
  modDev_truncAcc N hN s t (numPrimes * ℓ)

/-- **THE PAPER'S NORMALISED Delta_N BOUND (eq:modevbound).**  Under `2^(t+f) <= N` (the paper's
    `t = len N - f`), the normalised modular deviation of the loop4 truncated accumulate
    `Vtilde = apprAcc s t (numPrimes*ell)` from the exact CRT accumulate is at most
    `numPrimes * ell * 2^{-f}`.  A direct instantiation of the REUSED
    `modDev_truncAcc_normalized` at `P := numPrimes`.  This is the value shape the EH lattice
    post-processing tolerates. -/
theorem deltaN_trunc_bound_normalized (N : ℕ) (hN : 0 < N) (s : ℕ → ℕ) (t f numPrimes ℓ : ℕ)
    (htf : 2 ^ (t + f) ≤ N) :
    (modDev N (exactAcc s (numPrimes * ℓ)) (apprAcc s t (numPrimes * ℓ)) : ℚ) / N
      ≤ (numPrimes * ℓ : ℕ) / 2 ^ f :=
  modDev_truncAcc_normalized N hN s t f numPrimes ℓ htf

/-! ## 2. Welding the EXACT accumulate to R4's CRT double sum.

    The exact accumulate `exactAcc crtFlat (numPrimes * ell)` (the untruncated running sum the
    truncated `Vtilde` approximates) IS R4's exact bitwise CRT double sum
    `sum_j sum_{k<ell} r_{j,k} (u_j << k)`, whose `% L % N` equals `g^e % N`
    (`crt_reconstruction_modexp_bitwise`).  So `Vtilde -> g^e % N` within `Delta_N`. -/

/-- **GENERIC, reusable**: flatten a range sum over `n * m` into a `j`-outer, `k`-inner double sum.
    `sum_{i<n*m} f i = sum_{j<n} sum_{k<m} f (j*m + k)`.  The value-level bridge between the
    single-index accumulator `exactAcc` and R4's `sum_j sum_k` CRT double sum. -/
theorem sum_range_flatten (n m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (n * m), f i
      = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, f (j * m + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

/-- The flattened loop4 CRT summand over a raw `Nat` accumulator index `i`, mapping to prime
    `j = i / ell` (via a `Fin t` witness) and bit `k = i % ell`.  Total on `Nat` (out-of-range
    `j` contribute `0`); on the valid range `i = j*ell + k` (`j < t`, `k < ell`) it equals
    R4's per-term summand `r_{j,k} * (u_j << k)`. -/
noncomputable def crtFlat {t : ℕ} (p : Fin t → ℕ) (V ℓ : ℕ) (i : ℕ) : ℕ :=
  if h : i / ℓ < t then
    ((V % p ⟨i / ℓ, h⟩).testBit (i % ℓ)).toNat * (crtBasis p ⟨i / ℓ, h⟩ * 2 ^ (i % ℓ))
  else 0

/-- On the valid flat index `i = j*ell + k` (`j : Fin t`, `k < ell`, `ell > 0`), the total
    `crtFlat` summand equals R4's per-term CRT contribution `r_{j,k} * (u_j << k)`. -/
theorem crtFlat_apply {t : ℕ} (p : Fin t → ℕ) (V ℓ : ℕ) (j : Fin t) (k : ℕ) (hk : k < ℓ) :
    crtFlat p V ℓ (j * ℓ + k)
      = ((V % p j).testBit k).toNat * (crtBasis p j * 2 ^ k) := by
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (by omega)
  have hcomm : (↑j : ℕ) * ℓ + k = k + ℓ * ↑j := by ring
  have hdiv : (↑j * ℓ + k) / ℓ = ↑j := by
    rw [hcomm, Nat.add_mul_div_left k (↑j) hℓpos, Nat.div_eq_of_lt hk]; omega
  have hmod : (↑j * ℓ + k) % ℓ = k := by
    rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have hj : (↑j : ℕ) < t := j.isLt
  simp only [crtFlat, hdiv, hmod, dif_pos hj, Fin.eta]

/-- **THE EXACT ACCUMULATE IS R4's CRT DOUBLE SUM.**  The untruncated running accumulate
    `exactAcc (crtFlat p V ell) (t * ell)` (`t = numPrimes`) equals R4's exact bitwise CRT
    reconstruction double sum `sum_j sum_{k<ell} r_{j,k} (u_j << k)`.  This is the value the
    truncated fold `Vtilde = apprAcc (crtFlat ..) tbits (t*ell)` approximates within `Delta_N`. -/
theorem exactAcc_crtFlat_eq_crtDoubleSum {t : ℕ} (p : Fin t → ℕ) (V ℓ : ℕ) (_hℓ : 0 < ℓ) :
    exactAcc (crtFlat p V ℓ) (t * ℓ)
      = ∑ j : Fin t, ∑ k ∈ Finset.range ℓ,
          ((V % p j).testBit k).toNat * (crtBasis p j * 2 ^ k) := by
  rw [exactAcc_eq_sum_range, sum_range_flatten]
  rw [← Fin.sum_univ_eq_sum_range
      (fun j => ∑ k ∈ Finset.range ℓ, crtFlat p V ℓ (j * ℓ + k)) t]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k hk
  exact crtFlat_apply p V ℓ j k (Finset.mem_range.mp hk)

/-- **★ M2e VALUE-CORRECTNESS CHARACTERIZATION (Vtilde -> g^e mod N within Delta_N) ★.**
    Combining the exact-accumulate = R4-double-sum weld with R4's
    `crt_reconstruction_modexp_bitwise`, the EXACT loop4 accumulate `Ve := exactAcc (crtFlat ..)`
    satisfies `Ve % L % N = g^e % N` (exact factoring value), while the CIRCUIT's TRUNCATED
    accumulate `Vtilde := apprAcc (crtFlat ..) tbits (numPrimes*ell)` deviates from `Ve` by at most
    `Delta_N = numPrimes*ell*2^tbits` in the `modDev` metric (normalised `<= numPrimes*ell*2^{-f}`
    under `2^(tbits+f) <= N`).  Hence the fold output `Vtilde` approximates `g^e mod N` within the
    controlled truncation error `Delta_N`, which the EH lattice post-processing tolerates. -/
theorem crtFold_value_within_deltaN
    (g e N : ℕ) (hN : 2 ≤ N) {m : ℕ} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : ℕ} (p : Fin t → ℕ) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ ∏ i, p i)
    (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ℓ)
    (tbits f : ℕ) (htf : 2 ^ (tbits + f) ≤ N) :
    -- (a) the EXACT accumulate factors: Ve % L % N = g^e % N
    (exactAcc (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ) % (∏ i, p i) % N = g ^ e % N)
    ∧
    -- (b) the TRUNCATED circuit accumulate Vtilde deviates from Ve by at most Delta_N (integer)
    (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ))
        (apprAcc (crtFlat p (modexpProd g N m e) ℓ) tbits (t * ℓ)) ≤ t * ℓ * 2 ^ tbits)
    ∧
    -- (c) the paper's normalised Delta_N/N bound (eq:modevbound)
    ((modDev N (exactAcc (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ))
        (apprAcc (crtFlat p (modexpProd g N m e) ℓ) tbits (t * ℓ)) : ℚ) / N
      ≤ (t * ℓ : ℕ) / 2 ^ f) := by
  have hNpos : 0 < N := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [exactAcc_crtFlat_eq_crtDoubleSum p (modexpProd g N m e) ℓ hℓ]
    exact crt_reconstruction_modexp_bitwise g e N hN hm he p hp hco hL ℓ hfit
  · exact deltaN_trunc_bound N hNpos (crtFlat p (modexpProd g N m e) ℓ) tbits t ℓ
  · exact deltaN_trunc_bound_normalized N hNpos (crtFlat p (modexpProd g N m e) ℓ) tbits f t ℓ htf

/-! ## 3. NON-VACUITY: a REAL truncation (genuine dropped bit, nonzero bounded deviation).

    `s 0 = 5 = 0b101`, `t = 1` (drop the low bit), `N = 100`.  Exact accumulate after ONE add is
    `5`; the truncated accumulate is `truncShift 5 1 = 2 * (5/2) = 4` (the low bit `1` is DROPPED).
    So the deviation `modDev 100 5 4 = 1 != 0` -- a GENUINE truncation (not a `Delta = 0` collapse),
    strictly WITHIN the bound `A * 2^t = 1 * 2^1 = 2`.  Non-degenerate: summand nonzero, bit dropped,
    deviation nonzero-but-bounded. -/

/-- Concrete summand `s 0 = 5` (`= 0b101`, odd, so the low bit is genuinely dropped by `t = 1`). -/
def witSummand : ℕ → ℕ := fun i => if i = 0 then 5 else 0

/-- **NON-VACUITY (real dropped bit).**  With `A = 1` add, `t = 1`, the truncated accumulate
    `apprAcc witSummand 1 1 = 4` differs from the exact `exactAcc witSummand 1 = 5`: the low bit is
    genuinely dropped, so `modDev 100 5 4 = 1` -- NONZERO -- yet `<= A * 2^t = 2`.  Kernel-checked. -/
theorem deltaN_nonvacuity :
    exactAcc witSummand 1 = 5 ∧
    apprAcc witSummand 1 1 = 4 ∧
    modDev 100 (exactAcc witSummand 1) (apprAcc witSummand 1 1) = 1 ∧
    0 < modDev 100 (exactAcc witSummand 1) (apprAcc witSummand 1 1) ∧
    modDev 100 (exactAcc witSummand 1) (apprAcc witSummand 1 1) ≤ 1 * 2 ^ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [exactAcc, apprAcc, witSummand, truncShift, modDev, fwdDist] <;> decide

/-- The non-vacuity witness satisfies the GENERIC integer bound `modDev_truncAcc` at `A = 1`,
    `t = 1`, `N = 100` -- confirming the reused engine applies at a genuine truncation. -/
theorem deltaN_nonvacuity_from_engine :
    modDev 100 (exactAcc witSummand 1) (apprAcc witSummand 1 1) ≤ 1 * 2 ^ 1 :=
  modDev_truncAcc 100 (by norm_num) witSummand 1 1

/-! ## Verifier gate: all headlines sorry-free and axiom-clean. -/

#verify_clean exactAcc_eq_sum_range
#verify_clean sum_range_flatten
#verify_clean crtFlat_apply
#verify_clean exactAcc_crtFlat_eq_crtDoubleSum
#verify_clean deltaN_trunc_bound
#verify_clean deltaN_trunc_bound_normalized
#verify_clean crtFold_value_within_deltaN
#verify_clean deltaN_nonvacuity
#verify_clean deltaN_nonvacuity_from_engine

end FormalRV.Audit.Gidney2025.RealModexpTruncBound
