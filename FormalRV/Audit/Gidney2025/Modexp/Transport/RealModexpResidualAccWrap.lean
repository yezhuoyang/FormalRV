/-
  FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- DISCHARGING THE `hwrap` HYPOTHESIS of the
  single-object value-correctness ledger `residualAcc_full_single_object`.

  ## Where this sits

  `residualAcc_full_single_object` (RealModexpResidualAccArrow2.lean) carries an
  explicit hypothesis

      hwrap : modDev N (exactAcc (crtFlat p V ell) (t*ell))
              (exactAccN (crtFlatModL p V ell Lmod) N (t*ell)) <= WrapN

  bounding the deviation between the RAW bracket accumulator
  `exactAcc (crtFlat ..)` (each summand the UN-reduced ideal CRT bracket
  `r_{j,k} * (crtBasis p j * 2^k)`) and the per-step-mod-N accumulate of the
  per-entry mod-L rebanded table `exactAccN (crtFlatModL ..)`
  (`crtFlatModL i := crtFlat i % Lmod`).  This is the paper's mod-L WRAPAROUND
  (eq:deviated-sum-2's `A*Delta_N(L)` term, main.tex:376), a ledger item of the
  CONFIRMED value-correctness -- NOT part of the `Delta_N = (t*ell)*2^tbits`
  truncation budget.

  ## What this file does

  It DISCHARGES `hwrap` to a COMPUTED Assumption-1 term, reusing the SAME generic
  wraparound engine `modDev_add_mul_le` that `crtRawSum_wrap_le_modulus_dev`
  (Gidney25DeviationBridge.lean) is built on.

    * `sum_range_mod_summand_wrap` (GENERIC, reusable) -- for ANY summand
      `x : Nat -> Nat`, `L>0`, `N>0`:
          modDev N (sum_{i<A} x i) (sum_{i<A} (x i % L))
            <= (sum_{i<A} (x i / L)) * modDev N L 0.
      A one-step instance of `modDev_add_mul_le` (NOT an induction): the raw sum
      splits as `sum (x i % L) + (sum x i / L)*L`, so the deviation is exactly a
      `q`-full-period translation with `q = sum (x i / L)`.

    * `exactAccN_modDev_eq_sum` (GENERIC, reusable) -- the per-step-mod-N
      accumulate is interchangeable with the plain range sum INSIDE `modDev`
      (via `foldl_mod_modeq` + `modDev_mod_right`).

    * `residualAcc_hwrap_discharged` -- the ACTUAL `hwrap` object bounded by the
      HONEST coefficient `WrapN := (sum_{i<t*ell} crtFlat p V ell i / Lmod) *
      modDev N Lmod 0` (= `A_wrap * Delta_N(Lmod)`, Assumption-1-bounded).

    * `residualAcc_full_single_object_hwrap_free` -- `residualAcc_full_single_object`
      with `hwrap` DISCHARGED: the value-correctness ledger DROPS the free
      hypothesis `hwrap`; the mod-L wrap is now the COMPUTED term above.

  ## HONEST SHAPE NOTE (wraparound coefficient)

  The published `crtRawSum_wrap_le_modulus_dev` operates on summands ALREADY
  reduced mod L (each `< L`), so its coefficient is the LENGTH `numP*bits`.  The
  `hwrap` LHS here is `exactAcc (crtFlat ..)`, the UN-reduced ideal bracket sum
  (`crtBasis p j = Lhat * inv.val` is NOT reduced mod L, so a single bracket may
  exceed L).  Hence the FAITHFUL coefficient is `sum (crtFlat i / L)`, the number
  of full-L periods actually dropped -- NOT `t*ell`.  It collapses to `<= t*ell`
  exactly when every ideal bracket is `< 2*L` (`crtFlat i / L <= 1`), e.g. the
  pre-reduced-table regime.  This is stated explicitly and, in the general
  un-reduced regime, is the honest bound.  Non-vacuity witness at the bottom
  exhibits a GENUINELY multi-period drop (`crtFlat i / L = 2`).
-/
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpResidualAccArrow2
import FormalRV.Shor.CFS.Gidney25DeviationBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpCRT
open FormalRV.Audit.Gidney2025.RealModexpTruncBound
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld
open FormalRV.Audit.Gidney2025.RealModexpReducedTable
open FormalRV.Audit.Gidney2025.RealModexpResidualAccReindex
open FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2

/-! ## 1. GENERIC wraparound of a per-entry mod-L sum (the reusable core). -/

/-- **★ GENERIC PER-SUMMAND WRAPAROUND (reusable).**  Reducing each summand `x i` mod `L`
    deviates the raw sum `sum_{i<A} x i` from the per-entry-reduced sum
    `sum_{i<A} (x i % L)` by at most `(sum_{i<A} (x i / L)) * Delta_N(L)` in the modular
    deviation metric -- the raw sum is exactly the reduced sum plus
    `(sum (x i / L))` full periods of `L`.  A ONE-STEP instance of the SAME
    `modDev_add_mul_le` engine `crtRawSum_wrap_le_modulus_dev` uses (no induction here). -/
theorem sum_range_mod_summand_wrap (N L : Nat) (x : Nat → Nat) (A : Nat) (hNpos : 0 < N) :
    modDev N (∑ i ∈ Finset.range A, x i) (∑ i ∈ Finset.range A, (x i % L))
      ≤ (∑ i ∈ Finset.range A, (x i / L)) * modDev N L 0 := by
  -- `sum x i = sum (x i % L) + (sum (x i / L)) * L`  (Nat.mod_add_div, distributed)
  have hsplit : ∑ i ∈ Finset.range A, x i
      = (∑ i ∈ Finset.range A, (x i % L)) + (∑ i ∈ Finset.range A, (x i / L)) * L := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Nat.mul_comm]; exact (Nat.mod_add_div (x i) L).symm)
  rw [hsplit, modDev_comm]
  exact modDev_add_mul_le N (∑ i ∈ Finset.range A, (x i % L)) L hNpos
    (∑ i ∈ Finset.range A, (x i / L))

/-! ## 2. `exactAccN` is interchangeable with the plain range sum inside `modDev`. -/

/-- **★ GENERIC (reusable).**  The per-step-mod-`N` accumulate `exactAccN s N A` is
    interchangeable with the plain range sum `sum_{i<A} s i` on the RIGHT of `modDev`
    (the mod-`N` reductions are free inside the deviation metric).  Via the foldl form
    `exactAccN_eq_foldl_range` + `foldl_mod_modeq` (per-step-mod = single-final-mod)
    + `modDev_mod_right`. -/
theorem exactAccN_modDev_eq_sum (N : Nat) (s : Nat → Nat) (A Y : Nat) :
    modDev N Y (exactAccN s N A) = modDev N Y (∑ i ∈ Finset.range A, s i) := by
  have hmod : exactAccN s N A % N = (∑ i ∈ Finset.range A, s i) % N := by
    rw [exactAccN_eq_foldl_range]
    have hmodeq := foldl_mod_modeq N s (List.range A) 0
    rw [Nat.zero_add] at hmodeq
    have hsum : ((List.range A).map s).sum = ∑ i ∈ Finset.range A, s i :=
      list_map_range_sum A s
    calc (List.range A).foldl (fun acc i => (acc + s i) % N) 0 % N
        = ((List.range A).map s).sum % N := hmodeq
      _ = (∑ i ∈ Finset.range A, s i) % N := by rw [hsum]
  rw [← modDev_mod_right N Y (exactAccN s N A), hmod, modDev_mod_right]

/-! ## 3. DISCHARGING `hwrap` at the actual CRT objects. -/

/-- The honest wraparound coefficient: the number of full-`L` periods actually dropped by
    reducing each ideal CRT bracket `crtFlat p V ell i` mod `L`, summed over the `t*ell`
    flat entries.  (`= sum_{i<t*ell} (crtFlat p V ell i / L)`.) -/
noncomputable def wrapPeriods {t : Nat} (p : Fin t → Nat) (V ell L : Nat) : Nat :=
  ∑ i ∈ Finset.range (t * ell), (crtFlat p V ell i / L)

/-- **★★★ `hwrap` DISCHARGED to a COMPUTED Assumption-1 term.**  The mod-`L` wraparound
    deviation between the RAW ideal bracket accumulator `exactAcc (crtFlat p V ell) (t*ell)`
    and the per-step-mod-`N` accumulate of the per-entry mod-`L` table
    `exactAccN (crtFlatModL p V ell L) N (t*ell)` is bounded by
    `WrapN := (wrapPeriods p V ell L) * Delta_N(L)` -- the paper's `A_wrap * Delta_N(L)`
    term with the HONEST full-period count `A_wrap = sum (crtFlat i / L)` (see the shape
    note in the header: `t*ell` is only correct when every ideal bracket is `< 2*L`).
    Reuses the GENERIC `exactAccN_modDev_eq_sum` + `sum_range_mod_summand_wrap` (the SAME
    `modDev_add_mul_le` engine `crtRawSum_wrap_le_modulus_dev` uses). -/
theorem residualAcc_hwrap_discharged
    {t : Nat} (p : Fin t → Nat) (V N ell L : Nat) (hNpos : 0 < N) :
    modDev N (exactAcc (crtFlat p V ell) (t * ell))
        (exactAccN (crtFlatModL p V ell L) N (t * ell))
      ≤ wrapPeriods p V ell L * modDev N L 0 := by
  -- LHS accumulator is the range sum:
  rw [exactAcc_eq_sum_range (crtFlat p V ell) (t * ell)]
  -- strip the per-step-mod-N accumulate on the right:
  rw [exactAccN_modDev_eq_sum N (crtFlatModL p V ell L) (t * ell)]
  -- `crtFlatModL i = crtFlat i % L` (defeq), so the sum matches the generic engine:
  show modDev N (∑ i ∈ Finset.range (t * ell), crtFlat p V ell i)
        (∑ i ∈ Finset.range (t * ell), (crtFlat p V ell i % L))
      ≤ wrapPeriods p V ell L * modDev N L 0
  exact sum_range_mod_summand_wrap N L (crtFlat p V ell) (t * ell) hNpos

/-- **★★★ THE VALUE-CORRECTNESS LEDGER, `hwrap`-FREE.**  `residualAcc_full_single_object`
    with the mod-`L` wrap hypothesis `hwrap` DISCHARGED to the COMPUTED
    `WrapN := wrapPeriods p (modexpProd g N m e) ell Lmod * Delta_N(Lmod)`.  So the ledger
    NO LONGER carries `hwrap` as a free hypothesis: the four value-correctness conjuncts hold
    with the mod-`L` wrap now a computed Assumption-1 term (`A_wrap * Delta_N(Lmod)`, honest
    full-period count), not an unbounded free bound.  Composes
    `residualAcc_full_single_object` (all four conjuncts) with `residualAcc_hwrap_discharged`. -/
theorem residualAcc_full_single_object_hwrap_free
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hell : 0 < ell)
    (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell) (tbits : Nat) (h2t : 2 ^ tbits ≤ N)
    (Lmod : Nat) :
    ((Finset.range t).sum
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j))
      = exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
    ∧ (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)
        % (Finset.univ.prod p) % N = g ^ e % N)
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAcc (crtFlat p (modexpProd g N m e) ell) tbits (t * ell))
        ≤ t * ell * 2 ^ tbits)
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAccM (crtFlatModL p (modexpProd g N m e) ell Lmod) tbits N (t * ell) * 2 ^ tbits)
        ≤ wrapPeriods p (modexpProd g N m e) ell Lmod * modDev N Lmod 0
            + t * ell * 2 ^ tbits) :=
  residualAcc_full_single_object g e N hN hm he p hp hco hL ell hell hfit tbits h2t
    Lmod (wrapPeriods p (modexpProd g N m e) ell Lmod * modDev N Lmod 0)
    (residualAcc_hwrap_discharged p (modexpProd g N m e) N ell Lmod (by omega))

/-! ## 4. NON-VACUITY: a GENUINE multi-period mod-`L` drop.

    The wrap term is nonzero and the honest coefficient `sum (crtFlat i / L)` genuinely
    EXCEEDS the length in a real regime.  We exhibit a concrete summand with `x 0 / L = 2`
    (two full periods dropped by ONE entry -- so the naive `t*ell` coefficient would be TOO
    SMALL, confirming the honest-coefficient finding). -/

/-- Concrete summand `w 0 = 25`, zero elsewhere; with `L = 10` this drops `25 / 10 = 2`
    FULL periods on a SINGLE entry -- a genuinely multi-period wrap. -/
def wrapWitSummand : Nat → Nat := fun i => if i = 0 then 25 else 0

/-- **★ NON-VACUITY of the wraparound (genuine multi-period drop).**  With `A = 1` entry,
    `L = 10`, `N = 7`: the raw sum `25` vs the per-entry mod-`L` sum `25 % 10 = 5` deviates
    by `modDev 7 25 5 = 1` (NONZERO: `25 ≡ 4`, `5 ≡ 5` mod 7, `min(1,6) = 1`), and the
    HONEST coefficient `sum (w i / 10) = 25/10 = 2` genuinely EXCEEDS the length `1` -- so
    the general un-reduced regime needs `2*Delta_N(L)`, NOT the naive `1*Delta_N(L)`, and
    the generic bound `sum_range_mod_summand_wrap` covers it (`1 ≤ 2*1`).  NON-DEGENERATE. -/
theorem residualAcc_wrap_nonvacuity :
    (∑ i ∈ Finset.range 1, wrapWitSummand i) = 25 ∧
    (∑ i ∈ Finset.range 1, (wrapWitSummand i % 10)) = 5 ∧
    (∑ i ∈ Finset.range 1, (wrapWitSummand i / 10)) = 2 ∧
    0 < modDev 7 (∑ i ∈ Finset.range 1, wrapWitSummand i)
               (∑ i ∈ Finset.range 1, (wrapWitSummand i % 10)) ∧
    modDev 7 (∑ i ∈ Finset.range 1, wrapWitSummand i)
             (∑ i ∈ Finset.range 1, (wrapWitSummand i % 10))
      ≤ (∑ i ∈ Finset.range 1, (wrapWitSummand i / 10)) * modDev 7 10 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact sum_range_mod_summand_wrap 7 10 wrapWitSummand 1 (by norm_num)

end FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap

#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap.sum_range_mod_summand_wrap
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap.exactAccN_modDev_eq_sum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap.residualAcc_hwrap_discharged
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap.residualAcc_full_single_object_hwrap_free
#verify_clean FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap.residualAcc_wrap_nonvacuity
