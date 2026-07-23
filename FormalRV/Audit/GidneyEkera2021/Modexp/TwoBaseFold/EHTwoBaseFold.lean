/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold — Round 40: toward the paper-faithful TWO-BASE EH oracle
  and a MEASURED good-outcome bound on the same syntactic fold.

  Round 39 built the single-base multiplicative fold `ehWindowInPlaceReducedFold` and a `t`-pass `normSqDist`
  deviation bound.  This file:
   E (generic). `measured_good_transfer_of_normSqDist` — turns ANY `normSqDist ≤ δ` into a summed
     good-outcome bound `∑_good ideal − δ ≤ ∑_good phys` (via `prob_partial_meas_basis_sub_abs_le` +
     `sum_jointIdx_eq`; no reproof of Born algebra), applied to the fold PRE-QFT.
   A. `mixedSchedule`/`mixedInvSchedule` + `mixedSchedule_pairing` + `mulResidue_mixedSchedule_eq_twoBaseTarget`
     — the mixed two-base schedule realises `ehModexpGroupTarget g y_inv N x y = (g^x · y_inv^y) % N`.
   B. `cFlat` + `cFlat_normSq_sum` — flatten two exponent registers without a shadow state.
   C. `ehTwoBaseWindowedInPlaceReducedFold` + `..._normSqDist_le` — the two-base folded gate + its t-pass bound.

  NOTE (honest, see the header comment on the post-QFT bridge): `normSqDist` is invariant under basis
  PERMUTATIONS (`normSqDist_perm_invariant`) but NOT under a general unitary such as the QFT, so the additive
  `t`-pass fold deviation does not transfer through `liftedTwoRegQFT`.  The measured bound here is PRE-QFT.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFold
namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.SQIRPort (QState prob_partial_meas)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx normSqDist sum_jointIdx_eq prob_partial_meas_basis_sub_abs_le)
open FormalRV.Shor.WindowedArith (window windowed_exp)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (mulResidue mulResidue_eq_prod_mod)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold
  (schedule_pow_inv_pairing foldIdealState ehWindowInPlaceReducedFold ehWindowInPlaceReducedFold_normSqDist_le)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (cosetBandStateTwo cosetBandStateTwoExpSuperR)
open FormalRV.Shor.WindowedCircuit (expTopIdx)

/-! ### Deliverable E — the generic measured good-outcome transfer from a `normSqDist` bound. -/

/-- **★★ Deliverable E (generic) — a `normSqDist` bound gives a summed measured good-outcome bound.**  For any
    divisor `m ∣ full` (the measured register), if the physical and ideal states are within `normSqDist ≤ δ`,
    then over any good-outcome set the summed ideal probability minus `δ` is dominated by the summed physical
    probability.  Reuses `prob_partial_meas_basis_sub_abs_le` (per-outcome) + `sum_jointIdx_eq` (reindex to the
    full register, collapsing to `normSqDist`); no Born algebra is reproved. -/
theorem measured_good_transfer_of_normSqDist {m full : Nat} (h : m ∣ full)
    (phys ideal : QState full) (Good : Finset (Fin m)) (δ : ℝ)
    (hδ : normSqDist phys ideal ≤ δ) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector m x.val) ideal) - δ
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector m x.val) phys := by
  have hstep : ∀ x : Fin m,
      prob_partial_meas (basis_vector m x.val) ideal - prob_partial_meas (basis_vector m x.val) phys
        ≤ ∑ y : Fin (full / m),
            |Complex.normSq (ideal (jointIdx h x y) 0) - Complex.normSq (phys (jointIdx h x y) 0)| :=
    fun x => le_trans (le_abs_self _) (prob_partial_meas_basis_sub_abs_le ideal phys x h)
  have hsum : (∑ x ∈ Good, prob_partial_meas (basis_vector m x.val) ideal)
      - (∑ x ∈ Good, prob_partial_meas (basis_vector m x.val) phys)
      ≤ normSqDist phys ideal := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum (fun x _ => hstep x)) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
      (fun x _ _ => Finset.sum_nonneg (fun y _ => abs_nonneg _))) ?_
    rw [sum_jointIdx_eq h (fun i => |Complex.normSq (ideal i 0) - Complex.normSq (phys i 0)|)]
    apply le_of_eq
    unfold normSqDist
    exact Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)
  linarith [hsum, hδ]

/-! ### Deliverable A — the mixed two-base schedule realises the EH group target. -/

/-- The mixed base schedule: `y_inv` on the LOW `nE2` windows (second exponent register `e₂`), then `g` on the
    HIGH windows (first register `e₁`). -/
def mixedSchedule (g y_inv wE nE2 : Nat) : ℕ → ℕ :=
  fun k => if k < nE2 then y_inv ^ ((2 ^ wE) ^ k) else g ^ ((2 ^ wE) ^ (k - nE2))

/-- The matching mixed inverse schedule. -/
def mixedInvSchedule (ginv y_inv_inv wE nE2 : Nat) : ℕ → ℕ :=
  fun k => if k < nE2 then y_inv_inv ^ ((2 ^ wE) ^ k) else ginv ^ ((2 ^ wE) ^ (k - nE2))

/-- **★ Deliverable A — the mixed schedule is self-inverse mod `N` at every window** (from the two base
    pairings `g·ginv ≡ 1` and `y_inv·y_inv_inv ≡ 1`). -/
theorem mixedSchedule_pairing (g ginv y_inv y_inv_inv wE nE2 N : Nat)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) (k : Nat) :
    mixedSchedule g y_inv wE nE2 k * mixedInvSchedule ginv y_inv_inv wE nE2 k % N = 1 := by
  simp only [mixedSchedule, mixedInvSchedule]
  by_cases hk : k < nE2
  · rw [if_pos hk, if_pos hk]; exact schedule_pow_inv_pairing y_inv y_inv_inv N wE k hyi
  · rw [if_neg hk, if_neg hk]; exact schedule_pow_inv_pairing g ginv N wE (k - nE2) hgg

/-- The LOW windows of the concatenated exponent `x·(2^wE)^nE2 + y` (below `nE2`) are exactly the windows of
    the LOW register `y`. -/
theorem window_low (wE x y nE2 k : Nat) (hk : k < nE2) :
    window wE (x * (2 ^ wE) ^ nE2 + y) k = window wE y k := by
  unfold window
  rw [show (2 ^ wE) ^ nE2 = (2 ^ wE) ^ k * (2 ^ wE) ^ (nE2 - k) from by
        rw [← pow_add]; congr 1; omega,
    show x * ((2 ^ wE) ^ k * (2 ^ wE) ^ (nE2 - k)) + y
        = y + (x * (2 ^ wE) ^ (nE2 - k)) * (2 ^ wE) ^ k from by ring,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos wE) k),
    show x * (2 ^ wE) ^ (nE2 - k) = (x * (2 ^ wE) ^ (nE2 - k - 1)) * 2 ^ wE from by
      rw [mul_assoc]; congr 1; rw [← pow_succ]; congr 1; omega,
    Nat.add_mul_mod_self_right]

/-- The HIGH windows of the concatenated exponent `x·(2^wE)^nE2 + y` (at `nE2 + j`) are exactly the windows of
    the HIGH register `x` (requires `y < (2^wE)^nE2`). -/
theorem window_high (wE x y nE2 j : Nat) (hy : y < (2 ^ wE) ^ nE2) :
    window wE (x * (2 ^ wE) ^ nE2 + y) (nE2 + j) = window wE x j := by
  have hdiv : (x * (2 ^ wE) ^ nE2 + y) / (2 ^ wE) ^ nE2 = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos wE) nE2),
      Nat.div_eq_of_lt hy, Nat.zero_add]
  unfold window
  rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv]

/-- **★★ Deliverable A — the mixed-schedule multiplicative residue over the concatenated two-register exponent
    IS the EH two-base group target** `(g^x · y_inv^y) % N`.  The product splits at `nE2` into the `y_inv^y`
    (low) and `g^x` (high) factors via `Finset.prod_range_add` + `windowed_exp` on each base. -/
theorem mulResidue_mixedSchedule_eq_twoBaseTarget (wE nE1 nE2 g y_inv N x y : Nat)
    (hN : 0 < N) (hnE1 : 0 < nE1) (hy : y < (2 ^ wE) ^ nE2) (hx : x < (2 ^ wE) ^ nE1) :
    mulResidue wE (mixedSchedule g y_inv wE nE2) N (x * (2 ^ wE) ^ nE2 + y) (nE1 + nE2)
      = ehModexpGroupTarget g y_inv N x y := by
  have hlt : mulResidue wE (mixedSchedule g y_inv wE nE2) N (x * (2 ^ wE) ^ nE2 + y) (nE1 + nE2) < N := by
    obtain ⟨m, hm⟩ : ∃ m, nE1 + nE2 = m + 1 := ⟨nE1 + nE2 - 1, by omega⟩
    rw [hm]; exact Nat.mod_lt _ hN
  have hprod : (∏ k ∈ Finset.range (nE1 + nE2),
        (mixedSchedule g y_inv wE nE2 k) ^ window wE (x * (2 ^ wE) ^ nE2 + y) k)
      = y_inv ^ y * g ^ x := by
    rw [show nE1 + nE2 = nE2 + nE1 from Nat.add_comm _ _, Finset.prod_range_add]
    congr 1
    · rw [windowed_exp wE nE2 y_inv y hy]
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      simp only [mixedSchedule, if_pos hk]
      rw [window_low wE x y nE2 k hk, ← pow_mul]
      congr 1; ring
    · rw [windowed_exp wE nE1 g x hx]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [mixedSchedule, if_neg (by omega : ¬ nE2 + j < nE2)]
      rw [window_high wE x y nE2 j hy, show nE2 + j - nE2 = j from by omega, ← pow_mul]
      congr 1; ring
  rw [← Nat.mod_eq_of_lt hlt, mulResidue_eq_prod_mod, hprod, ehModexpGroupTarget, Nat.mul_comm]

/-! ### Deliverable B — flatten the two exponent registers (no shadow state). -/

/-- The coefficient flattening: the combined-exponent coefficient reads `c` at the two-register decomposition
    `x = e / (2^wE)^nE2`, `y = e % (2^wE)^nE2`. -/
def cFlat (wE nE2 : Nat) (c : ℕ → ℕ → ℂ) : ℕ → ℂ :=
  fun e => c (e / (2 ^ wE) ^ nE2) (e % (2 ^ wE) ^ nE2)

/-- **★ Deliverable B — the flattened norm sum reindexes to the product of the two exponent ranges** (via the
    `(x,y) ↦ x·(2^wE)^nE2 + y` bijection between `range ((2^wE)^(nE1+nE2))` and the product range). -/
theorem cFlat_normSq_sum (wE nE1 nE2 : Nat) (c : ℕ → ℕ → ℂ) :
    (∑ e ∈ Finset.range ((2 ^ wE) ^ (nE1 + nE2)), Complex.normSq (cFlat wE nE2 c e))
      = ∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
          Complex.normSq (c x y) := by
  have hM2 : 0 < (2 ^ wE) ^ nE2 := pow_pos (Nat.two_pow_pos wE) nE2
  rw [pow_add, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun e => (e / (2 ^ wE) ^ nE2, e % (2 ^ wE) ^ nE2))
    (fun p => p.1 * (2 ^ wE) ^ nE2 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_range] at he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ hM2⟩
    rw [Nat.mul_comm] at he
    exact Nat.div_lt_of_lt_mul he
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    calc p.1 * (2 ^ wE) ^ nE2 + p.2
        < p.1 * (2 ^ wE) ^ nE2 + (2 ^ wE) ^ nE2 := by omega
      _ = (p.1 + 1) * (2 ^ wE) ^ nE2 := by ring
      _ ≤ (2 ^ wE) ^ nE1 * (2 ^ wE) ^ nE2 := Nat.mul_le_mul_right _ hp.1
  · intro e _
    show (e / (2 ^ wE) ^ nE2) * (2 ^ wE) ^ nE2 + e % (2 ^ wE) ^ nE2 = e
    rw [Nat.mul_comm]; exact Nat.div_add_mod e ((2 ^ wE) ^ nE2)
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 : (p.1 * (2 ^ wE) ^ nE2 + p.2) / (2 ^ wE) ^ nE2 = p.1 := by
      rw [Nat.mul_comm p.1 ((2 ^ wE) ^ nE2), Nat.mul_add_div hM2, Nat.div_eq_of_lt hp.2, Nat.add_zero]
    have h2 : (p.1 * (2 ^ wE) ^ nE2 + p.2) % (2 ^ wE) ^ nE2 = p.2 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
    show ((p.1 * (2 ^ wE) ^ nE2 + p.2) / (2 ^ wE) ^ nE2,
      (p.1 * (2 ^ wE) ^ nE2 + p.2) % (2 ^ wE) ^ nE2) = p
    exact Prod.ext h1 h2
  · intro e _
    rfl

/-! ### Deliverable C — the two-base folded gate and its `t`-pass deviation bound. -/

/-- **★ Deliverable C — the literal TWO-BASE folded gate**: `ehWindowInPlaceReducedFold` over `nE1+nE2` windows
    with the mixed schedule (`y_inv` on the low `nE2`, `g` on the high `nE1`). -/
noncomputable def ehTwoBaseWindowedInPlaceReducedFold
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv : Nat) : Gate :=
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold wE wM bits N numWin
    (nE1 + nE2) (mixedSchedule g y_inv wE nE2) (mixedInvSchedule ginv y_inv_inv wE nE2)

/-- **★★ Deliverable C — the TWO-BASE `t`-pass deviation bound** on the literal two-base folded gate:
    `≤ (nE1+nE2) · (∑ₓ∑ᵧ ‖c x y‖²) · (4·numWin/2^cm)`.  The physical LHS contains
    `uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFold) · (initial two-coset state)`; the ideal state
    is the `nE1+nE2`-pass ideal residue trajectory whose per-branch residue is `ehModexpGroupTarget` (Deliverable A). -/
theorem ehTwoBaseWindowedInPlaceReducedFold_normSqDist_le
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2)) :
    normSqDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
            (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
          * FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.foldIdealState wE wM bits numWin (nE1 + nE2)
              N cm (mixedSchedule g y_inv wE nE2) (cFlat wE nE2 c) 0)
        (FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.foldIdealState wE wM bits numWin (nE1 + nE2)
            N cm (mixedSchedule g y_inv wE nE2) (cFlat wE nE2 c) (nE1 + nE2))
      ≤ (↑(nE1 + nE2))
          * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
                Complex.normSq (c x y)) * (4 * (numWin : ℝ) / 2 ^ cm)) := by
  rw [← cFlat_normSq_sum wE nE1 nE2 c]
  exact FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_normSqDist_le
    wE wM bits N numWin (nE1 + nE2) cm (mixedSchedule g y_inv wE nE2) (mixedInvSchedule ginv y_inv_inv wE nE2)
    (cFlat wE nE2 c) hwM hwEM hb1 hbits hN hnw hN1
    (mixedSchedule_pairing g ginv y_inv y_inv_inv wE nE2 N hgg hyi) hbudget hle (nE1 + nE2) (le_refl _)

/-! ### Deliverable 0 — compose the arithmetic target into the fold ideal state + the measured instantiation. -/

/-- **★ Deliverable 0A — the two-base ideal target state**: the exponent superposition whose per-branch
    multiplicand residue IS the EH group target `ehModexpGroupTarget g y_inv N x y`, indexed by the two
    exponent registers `(x, y)` (branch `x·(2^wE)^nE2 + y`). -/
noncomputable def twoBaseFoldIdealTargetState (wE wM bits numWin nE1 nE2 N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdx wE wM bits numWin (nE1 + nE2))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
    c x y • cosetBandStateTwo wE wM bits numWin (nE1 + nE2) N cm 0 (ehModexpGroupTarget g y_inv N x y)
      (x * (2 ^ wE) ^ nE2 + y)

/-- **★★ Deliverable 0A — the `nE1+nE2`-pass ideal fold state IS the two-base EH target state.**  Composes
    `mulResidue_mixedSchedule_eq_twoBaseTarget` (residue) + the `cFlat` reindex (coefficients) into the
    fold-state theorem (fixes the Round-40 overclaim that these were not welded). -/
theorem foldIdealState_mixedSchedule_eq_twoBaseTarget
    (wE wM bits numWin nE1 nE2 N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) (hnE1 : 0 < nE1) :
    foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2) (cFlat wE nE2 c) (nE1 + nE2)
      = twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c := by
  have hM2 : 0 < (2 ^ wE) ^ nE2 := pow_pos (Nat.two_pow_pos wE) nE2
  unfold foldIdealState cosetBandStateTwoExpSuperR twoBaseFoldIdealTargetState
  rw [show (2 ^ wE) ^ (nE1 + nE2) = (2 ^ wE) ^ nE1 * (2 ^ wE) ^ nE2 from pow_add _ _ _,
    ← Finset.sum_product']
  refine Finset.sum_nbij' (fun e => (e / (2 ^ wE) ^ nE2, e % (2 ^ wE) ^ nE2))
    (fun p => p.1 * (2 ^ wE) ^ nE2 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_range] at he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ hM2⟩
    rw [Nat.mul_comm] at he; exact Nat.div_lt_of_lt_mul he
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    calc p.1 * (2 ^ wE) ^ nE2 + p.2
        < p.1 * (2 ^ wE) ^ nE2 + (2 ^ wE) ^ nE2 := by omega
      _ = (p.1 + 1) * (2 ^ wE) ^ nE2 := by ring
      _ ≤ (2 ^ wE) ^ nE1 * (2 ^ wE) ^ nE2 := Nat.mul_le_mul_right _ hp.1
  · intro e _
    show (e / (2 ^ wE) ^ nE2) * (2 ^ wE) ^ nE2 + e % (2 ^ wE) ^ nE2 = e
    rw [Nat.mul_comm]; exact Nat.div_add_mod e ((2 ^ wE) ^ nE2)
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 : (p.1 * (2 ^ wE) ^ nE2 + p.2) / (2 ^ wE) ^ nE2 = p.1 := by
      rw [Nat.mul_comm p.1 ((2 ^ wE) ^ nE2), Nat.mul_add_div hM2, Nat.div_eq_of_lt hp.2, Nat.add_zero]
    have h2 : (p.1 * (2 ^ wE) ^ nE2 + p.2) % (2 ^ wE) ^ nE2 = p.2 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
    show ((p.1 * (2 ^ wE) ^ nE2 + p.2) / (2 ^ wE) ^ nE2,
      (p.1 * (2 ^ wE) ^ nE2 + p.2) % (2 ^ wE) ^ nE2) = p
    exact Prod.ext h1 h2
  · intro e he
    rw [Finset.mem_range] at he
    have hylt : e % (2 ^ wE) ^ nE2 < (2 ^ wE) ^ nE2 := Nat.mod_lt _ hM2
    have hxlt : e / (2 ^ wE) ^ nE2 < (2 ^ wE) ^ nE1 := by
      rw [Nat.mul_comm] at he; exact Nat.div_lt_of_lt_mul he
    have hde : (e / (2 ^ wE) ^ nE2) * (2 ^ wE) ^ nE2 + e % (2 ^ wE) ^ nE2 = e := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod e ((2 ^ wE) ^ nE2)
    have hmul : mulResidue wE (mixedSchedule g y_inv wE nE2) N e (nE1 + nE2)
        = ehModexpGroupTarget g y_inv N (e / (2 ^ wE) ^ nE2) (e % (2 ^ wE) ^ nE2) := by
      have hkey := mulResidue_mixedSchedule_eq_twoBaseTarget wE nE1 nE2 g y_inv N
        (e / (2 ^ wE) ^ nE2) (e % (2 ^ wE) ^ nE2) hN hnE1 hylt hxlt
      rwa [hde] at hkey
    show c (e / (2 ^ wE) ^ nE2) (e % (2 ^ wE) ^ nE2)
          • cosetBandStateTwo wE wM bits numWin (nE1 + nE2) N cm 0
              (mulResidue wE (mixedSchedule g y_inv wE nE2) N e (nE1 + nE2)) e
        = c (e / (2 ^ wE) ^ nE2) (e % (2 ^ wE) ^ nE2)
          • cosetBandStateTwo wE wM bits numWin (nE1 + nE2) N cm 0
              (ehModexpGroupTarget g y_inv N (e / (2 ^ wE) ^ nE2) (e % (2 ^ wE) ^ nE2))
              ((e / (2 ^ wE) ^ nE2) * (2 ^ wE) ^ nE2 + e % (2 ^ wE) ^ nE2)
    rw [hmul, hde]

/-- **★★ Deliverable 0B — the measured good-outcome bound on the ACTUAL two-base folded gate + EH target
    state.**  Instantiates `measured_good_transfer_of_normSqDist` at the literal
    `uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFold) · foldIdealState 0` and the two-base ideal
    target `twoBaseFoldIdealTargetState` (whose residues are `ehModexpGroupTarget`) — fixing the Round-40
    overclaim that the measured transfer was only generic.  PRE-QFT (see the file header on the post-QFT bridge). -/
theorem ehTwoBaseWindowedInPlaceReducedFold_measured_good_transfer
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ) {mDim : Nat}
    (hm : mDim ∣ 2 ^ expTopIdx wE wM bits numWin (nE1 + nE2))
    (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2))
    (Good : Finset (Fin mDim)) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector mDim x.val)
        (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))
      - ((↑(nE1 + nE2)) * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
            Complex.normSq (c x y)) * (4 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector mDim x.val)
          (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
              (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
            * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                (cFlat wE nE2 c) 0) := by
  refine measured_good_transfer_of_normSqDist hm _ _ Good _ ?_
  rw [← foldIdealState_mixedSchedule_eq_twoBaseTarget wE wM bits numWin nE1 nE2 N cm g y_inv c hN hnE1]
  exact ehTwoBaseWindowedInPlaceReducedFold_normSqDist_le wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv
    cm c hwM hwEM hb1 hbits hN hnw hN1 hgg hyi hbudget hle

-- Round 40 — the two-base EH oracle + measured good-outcome bound.  All axioms ⊆ {propext, Classical.choice,
-- Quot.sound}.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.measured_good_transfer_of_normSqDist
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.foldIdealState_mixedSchedule_eq_twoBaseTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.ehTwoBaseWindowedInPlaceReducedFold_measured_good_transfer
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.mixedSchedule_pairing
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.window_low
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.window_high
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.mulResidue_mixedSchedule_eq_twoBaseTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.cFlat_normSq_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.ehTwoBaseWindowedInPlaceReducedFold_normSqDist_le

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold
