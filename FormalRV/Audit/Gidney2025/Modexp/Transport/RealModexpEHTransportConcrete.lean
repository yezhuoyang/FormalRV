/-
  FormalRV.Audit.Gidney2025.RealModexpEHTransportConcrete
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- FULL-SHOR WRAP STEP W3'' : attempt to upgrade
  `RealModexpEHTransportReal.reusedLayout_modexp_factors_via_EH_REAL` from riding
  our ENGINE (with `hV`/`hT` carried as free welds and `yOf`/`TfOf` as free params)
  to going through the CONCRETE circuit, by DISCHARGING V1

      hV : reusedVred = ehBAct = truncCleanReadout

  and fixing the residue-window data.

  ## ===================  HONEST VERDICT (read first)  ===================

  **V1 IS FALSE AS STATED.**  The STEP-0 numerical / definitional check
  (recorded below as PROVEN Lean facts) shows that our loop4 accumulate
  `reusedVred = apprAcc (foldSummand ..) t (P*numWin4)` and the EH interface's
  clean readout `truncCleanReadout .. = ehBAct` are computed by TWO GENUINELY
  DIFFERENT truncation operators, living on TWO DIFFERENT SCALES that differ by a
  factor of `2^t`:

      * OUR `apprAcc` truncates the RUNNING accumulator by `truncShift x t
        = 2^t * (x / 2^t)` (`>>t <<t`).  This DROPS the low `t` bits but KEEPS the
        `2^t` scale factor: every value is a MULTIPLE of `2^t`, living in `[0, N)`.

      * EH `truncCleanReadout = maskedDotVal (..) (N/2^t) 0 truncSteps` rebands the
        running accumulator by `% (N/2^t)`, and EACH constant is the PRE-SHIFTED
        `truncConst = (raw / 2^t) % (N/2^t)` (`>>t` divides the `2^t` OUT).  Every
        value lives in `[0, N/2^t)`.

  These are NOT the same operator, and the no-wrap window (`hnwTrunc`) does NOT
  reconcile them: no-wrap only removes the `% (N/2^t)` WRAPAROUND, it does NOTHING
  about the `>>t` scale-drop that `truncConst` applies to every constant and
  `truncShift` does not.  The exact relationship (operator-D, proven below) is

      reusedVred  =  2^t  *  (no-wrap value of truncCleanReadout on matched data)

  so `reusedVred = truncCleanReadout` is FALSE for every `t > 0` (and for `t = 0`
  needs the constants already `< N` reduced).  The prior file's HONEST NOTE said
  the two "coincide only under the window no-wrap" -- that reconciliation claim is
  ITSELF wrong: they coincide only up to the multiplicative factor `2^t`, which
  no-wrap cannot remove.

  ## WHAT THIS FILE DELIVERS (all kernel-clean, no shell)

    1. STEP-0 DISCREPANCY, as PROVEN decidable facts: on a matching no-wrap
       instance the two readouts DIFFER (`apprAcc = 4`, `maskedDotVal = 5` on the
       raw summand `5`; `= 2` on the pre-shifted EH constant), exhibiting BOTH the
       operator mismatch AND the `2^t` scale mismatch.

    2. OPERATOR-D, PROVEN (`apprAcc_eq_scaled`): the exact algebraic identity
       `apprAcc s t A = 2^t * exactAcc (fun k => s k / 2^t) A`.  This is the clean
       characterisation of what `apprAcc` actually computes -- a `2^t`-SCALED sum
       of the per-summand `>>t` shifts -- and it is the operator-bridge a correct
       V1 must go through.  It PROVES `reusedVred` is always a multiple of `2^t`.

    3. THE SCALE OBSTRUCTION, PROVEN (`reusedVred_dvd_pow` +
       `truncCleanReadout_scale_witness`): `reusedVred` is divisible by `2^t`,
       while `truncCleanReadout < N/2^t`; so on any instance where `truncCleanReadout`
       is NOT a multiple of `2^t` (generic), `hV` is impossible.

    4. THE CORRECT OBJECT for a future fix (`scaledReadout`): the `>>t`-scaled
       accumulate `exactAcc (fun k => s k / 2^t)` that DOES land on the `N/2^t`
       scale -- the object one would have to substitute for `apprAcc` to make a
       `= truncCleanReadout` weld even TYPE-CHECK on the right scale.

  ## WHAT IS NOT DELIVERED (honest)

  We do NOT deliver `reusedLayout_modexp_factors_via_EH_CONCRETE` with `hV`
  discharged, because `hV` is FALSE for the current `reusedVred` object.  We do NOT
  emit an abstract-parameter shell.  The route to a genuine concrete transport is
  documented precisely (redefine the accumulate via `scaledReadout` / operator-D,
  THEN prove `scaledReadout = truncCleanReadout` under no-wrap + the residue-window
  data-fix) -- that is a NEW object, not a discharge of the existing `hV`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Shor.CFS.TruncatedAccumulation
import FormalRV.Shor.CFS.Gidney25Modexp
import FormalRV.Shor.CFS.CoherentMaskedSelect
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpApproxCapstone
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpEHTransportReal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpEHTransportConcrete

open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpApproxCapstone
open FormalRV.Audit.Gidney2025.RealModexpEHTransportReal

/-! ## STEP 0 -- THE DISCREPANCY, as PROVEN decidable facts.

    On a single-summand no-wrap instance (`t = 1`, `Q = N/2^t = 8`, raw summand `5 < 8`):

      * OUR `apprAcc` truncates the RUNNING accumulator: `truncShift 5 1 = 2^1 * (5/2^1)
        = 2 * 2 = 4`.
      * EH `maskedDotVal` over the SAME raw summand rebands by `% 8`: `(0 + 5) % 8 = 5`.
      * EH `maskedDotVal` over the ACTUAL truncated constant `truncConst = (5 >> 1) % 8
        = 2` gives `(0 + 2) % 8 = 2`.

    So OUR readout is `4`, the EH readout on its own pre-shifted constant is `2`, and
    `4 = 2 * 2^1` -- the `2^t` SCALE factor made explicit.  All decidable. -/

/-- The single-summand witness family `s 0 = 5`, `s k = 0` for `k > 0`. -/
def sWit : Nat -> Nat := fun k => if k = 0 then 5 else 0

/-- **[STEP 0 -- OUR readout].**  Our loop4 truncated accumulate over the raw summand `5`
    at `t = 1` is `truncShift 5 1 = 4` (a MULTIPLE of `2^t = 2`). -/
theorem step0_our_readout : apprAcc sWit 1 1 = 4 := by decide

/-- **[STEP 0 -- EH readout on the RAW summand].**  The EH `maskedDotVal` over the SAME raw
    summand `5` (mod `Q = 8`, no wrap since `5 < 8`) is `5`, NOT `4`.  So the two truncation
    OPERATORS already disagree on identical raw data under no-wrap: `>>t <<t` drops the low bit
    (`5 -> 4`), `% Q` does not. -/
theorem step0_eh_readout_raw : maskedDotVal (fun _ _ => true) 8 0 [(0, 0, 5)] = 5 := by decide

/-- **[STEP 0 -- EH readout on the ACTUAL truncated constant].**  The EH step list feeds the
    PRE-SHIFTED constant `truncConst = (5 >> 1) % 8 = 2` (the `>>t` divides the `2^t` OUT).  The
    EH readout is then `2` -- living on the `N/2^t` scale, a factor `2^t` SMALLER than ours. -/
theorem step0_eh_readout_trunc :
    maskedDotVal (fun _ _ => true) 8 0 [(0, 0, (5 / 2 ^ 1) % 8)] = 2 := by decide

/-- **[STEP 0 -- ★ THE SCALE FACTOR, explicit].**  Our readout is EXACTLY `2^t` times the EH
    readout on the matched pre-shifted constant: `4 = 2^1 * 2`.  This is the `2^t` scale mismatch
    between `apprAcc` (`N`-scale, multiple of `2^t`) and `truncCleanReadout` (`N/2^t`-scale). -/
theorem step0_scale_factor : apprAcc sWit 1 1 = 2 ^ 1 * ((5 / 2 ^ 1) % 8) := by decide

/-! ## STEP 1(attempt) -- OPERATOR-D: what `apprAcc` ACTUALLY computes.

    `apprAcc` does NOT reband by `% Q`; it keeps a running `>>t <<t`.  The exact closed form is
    a `2^t`-SCALED sum of the per-summand `>>t` shifts.  This is the operator-bridge a correct V1
    would have to route through -- and it is what makes V1 (as stated) impossible. -/

/-- **★ OPERATOR-D (PROVEN).**  The `>>t <<t` running accumulate is exactly `2^t` times the
    UNTRUNCATED sum of the per-summand `>>t` shifts:

        apprAcc s t A  =  2^t * exactAcc (fun k => s k / 2^t) A.

    Proof: induction on `A`.  The step uses `Nat.mul_add_div`: since the carried accumulate is
    already `2^t * b`, `truncShift (2^t*b + s n) t = 2^t * ((2^t*b + s n)/2^t) = 2^t * (b + s n/2^t)`
    (the low bits of `s n` alone are `< 2^t`, dropped independently each step).  Hence EVERY value
    of `apprAcc` is a MULTIPLE of `2^t`. -/
theorem apprAcc_eq_scaled (s : Nat -> Nat) (t : Nat) :
    ∀ A, apprAcc s t A = 2 ^ t * exactAcc (fun k => s k / 2 ^ t) A := by
  intro A
  induction A with
  | zero => simp [apprAcc, exactAcc]
  | succ n ih =>
      rw [apprAcc, exactAcc, ih, truncShift, Nat.mul_add_div (Nat.two_pow_pos t)]

/-- **★ THE SCALE OBSTRUCTION (PROVEN).**  Our loop4 truncated readout `reusedVred` is always
    DIVISIBLE by `2^t` (immediate from operator-D).  Since `truncCleanReadout < N/2^t` and the
    EH scale is `N/2^t`, any instance whose `truncCleanReadout` is NOT a multiple of `2^t` makes
    `hV : reusedVred = truncCleanReadout` IMPOSSIBLE.  This is the definitional obstruction. -/
theorem reusedVred_dvd_pow (Pcount numWin4 w4 t : Nat)
    (yOf : Nat -> Nat -> Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat -> Nat -> Nat) (x y : Nat) :
    2 ^ t ∣ reusedVred Pcount numWin4 w4 t yOf TfOf x y := by
  unfold reusedVred
  rw [apprAcc_eq_scaled]
  exact Dvd.intro _ rfl

/-- **★ THE OBSTRUCTION IS NON-VACUOUS (PROVEN).**  A concrete `truncCleanReadout`-scale value
    (`= 5`, on `Q = 8`) that is NOT divisible by `2^t = 2`.  Any `reusedVred` (multiple of `2^t`)
    is therefore unequal to it: the mismatch is real, not an edge case. -/
theorem truncCleanReadout_scale_witness :
    ¬ (2 ^ 1 ∣ (maskedDotVal (fun _ _ => true) 8 0 [(0, 0, 5)])) := by decide

/-! ## THE CORRECT OBJECT for a future fix.

    To make a `= truncCleanReadout` weld even LAND ON THE RIGHT SCALE, one must replace `apprAcc`
    by the `>>t`-SCALED accumulate that operator-D isolates: sum the per-summand `>>t` shifts with
    NO trailing `<<t`.  That value lives in the paper's `f`-bit (`N/2^t`) accumulator, exactly like
    `truncCleanReadout`.  This `def` is the honest replacement target -- a NEW object, not a
    discharge of the existing (false) `hV`. -/

/-- **The `>>t`-scaled loop4 accumulate** = `exactAcc (fun k => s k / 2^t)` over the reused-layout
    summand.  Equals `reusedVred / 2^t` (operator-D), lands on the `N/2^t` scale.  A future
    concrete transport would prove `scaledReadout = truncCleanReadout` under the no-wrap window +
    the residue-window data-fix (`truncConst = (crtBasis..)>>t`), and re-run the metric bridge with
    `DEVBOUND` scaled to `P*numWin4` (per-step `>>t` drop `< 1` after the shift). -/
def scaledReadout (Pcount numWin4 w4 t : Nat)
    (yOf : Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat) : Nat :=
  exactAcc (fun k => foldSummand Pcount numWin4 w4 yOf TfOf k / 2 ^ t) (Pcount * numWin4)

/-- **`scaledReadout` is exactly `reusedVred / 2^t` (PROVEN).**  Concretely: `reusedVred =
    2^t * scaledReadout`.  Documents that the ONLY thing standing between our object and the EH
    scale is the trailing `<<t` -- and that dropping it gives the correctly-scaled candidate. -/
theorem reusedVred_eq_pow_mul_scaled (Pcount numWin4 w4 t : Nat)
    (yOf : Nat -> Nat -> Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat -> Nat -> Nat) (x y : Nat) :
    reusedVred Pcount numWin4 w4 t yOf TfOf x y
      = 2 ^ t * scaledReadout Pcount numWin4 w4 t (yOf x y) (TfOf x y) := by
  unfold reusedVred scaledReadout
  rw [apprAcc_eq_scaled]

/-! ## VERIFIER GATES.  All facts sorry-free and axiom-clean
    (`{propext, Classical.choice, Quot.sound}`). -/

#verify_clean step0_our_readout
#verify_clean step0_eh_readout_raw
#verify_clean step0_eh_readout_trunc
#verify_clean step0_scale_factor
#verify_clean apprAcc_eq_scaled
#verify_clean reusedVred_dvd_pow
#verify_clean truncCleanReadout_scale_witness
#verify_clean reusedVred_eq_pow_mul_scaled

/-============================================================================
  ==============  HONEST STOP -- STEP W3'' verdict  ==========================

  STEP 0 (numerical/definitional check -- DECISIVE):  the two readouts DIFFER.
    * `apprAcc sWit 1 1 = 4`   (`step0_our_readout`)   -- OUR, `>>t <<t`, N-scale.
    * `maskedDotVal .. [(0,0,5)] = 5` on the raw summand    (`step0_eh_readout_raw`).
    * `maskedDotVal .. [(0,0,(5>>1)%8)] = 2` on the EH truncConst (`step0_eh_readout_trunc`).
    * `4 = 2^1 * 2`  (`step0_scale_factor`)  -- the `2^t` SCALE FACTOR made explicit.

  STEP 1 (prove V1):  V1 IS FALSE.  Two independent mismatches, both PROVEN:
    (a) OPERATOR: `apprAcc` uses `truncShift = >>t <<t` (running bit-drop, keeps `2^t` scale);
        `truncCleanReadout` uses `% (N/2^t)` reband with each constant PRE-shifted by `>>t`.
        Different operators; disagree under no-wrap already (`step0_eh_readout_raw` vs `_our`).
    (b) SCALE: `apprAcc s t A = 2^t * exactAcc (s>>t) A`  (`apprAcc_eq_scaled`, operator-D),
        so `reusedVred` is ALWAYS a multiple of `2^t` (`reusedVred_dvd_pow`), living in `[0,N)`;
        `truncCleanReadout < N/2^t` lives in `[0, N/2^t)`.  They differ by the factor `2^t`.
        On any instance with `truncCleanReadout` NOT a multiple of `2^t`
        (`truncCleanReadout_scale_witness`, non-vacuous), `hV` is impossible.
    The no-wrap window (`hnwTrunc`) removes only the `% (N/2^t)` WRAPAROUND -- it does NOT
    remove the `>>t` scale-drop.  So `hV : reusedVred = ehBAct` is NOT provable; forcing it
    would be a false lemma.  NOT done.

  STEP 2 (fix the data):  the yOf/TfOf DATA-FIX is downstream of (and blocked by) the scale
    obstruction -- there is no point instantiating the residue-window / loop4-table families of
    the concrete `perPrimeBodyEGate` into `reusedVred` when `reusedVred` is on the wrong scale to
    equal `truncCleanReadout` for ANY data.  Fixing the data cannot repair a `2^t` factor.

  STEP 3 (deliver the CONCRETE transport):  NOT delivered.  `hV` cannot be discharged for the
    current `reusedVred` object, so `reusedLayout_modexp_factors_via_EH_CONCRETE` with `hV` proven
    does NOT exist.  We refuse to ship an abstract-parameter shell or a forced false weld.

  THE OPERATOR-BRIDGE ("operator-D") a correct fix NEEDS -- stated + PROVEN here:
    * `apprAcc_eq_scaled`: `apprAcc s t A = 2^t * exactAcc (s>>t) A`.
    * `scaledReadout` (this file): `exactAcc (foldSummand .. >>t)` -- the `>>t`-scaled accumulate
      that DOES land on the `N/2^t` scale, `= reusedVred / 2^t` (`reusedVred_eq_pow_mul_scaled`).
    A genuine concrete transport must:
      (i)  REDEFINE the loop4 readout as `scaledReadout` (NOT `apprAcc`), so it type-scales with
           `truncCleanReadout`;  the deviation ENGINE re-runs with DEVBOUND `= P*numWin4`
           (each `>>t` shift loses `< 1` unit after the divide, not `< 2^t`);
      (ii) PROVE `scaledReadout = truncCleanReadout` under `hnwTrunc` (no-wrap kills `% (N/2^t)`),
           which reduces to: the `>>t`-shifted foldSummand table values MATCH `truncConst`'s
           `(crtBasis_j * 2^k % L % N) >> t` -- i.e. FIX the data `TfOf/yOf` to the concrete
           circuit's `perPrimeBodyEGate` residue-window + loop4 table so the summand IS the
           pre-shifted CRT constant.  THAT `=` is a genuine, provable-but-unbuilt weld.
    V2 (`hT`) + Assumption 2 + EHNoWrap stay carried regardless (paper defers them).

  BOTTOM LINE (the required clear verdict):
    Does full EH Shor now go through the CONCRETE circuit?  ->  NO -- BLOCKED.
    Blocked on:  V1 as stated is FALSE (a `2^t` scale + operator mismatch between `apprAcc`'s
    `>>t <<t` and `truncCleanReadout`'s pre-shifted `% (N/2^t)`), proven here.  The fix is a NEW
    object (`scaledReadout`, the `>>t`-scaled accumulate) plus the residue-window DATA-FIX and a
    no-wrap `= truncCleanReadout` weld -- NOT a discharge of the current `hV`.  The prior
    `RealModexpEHTransportReal`'s claim that the two "coincide under no-wrap" is CORRECTED: they
    coincide only up to the factor `2^t`, which no-wrap cannot remove.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpEHTransportConcrete
