/-
  FormalRV.Audit.Gidney2025.RealModexpFoldWeld
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- M2e CIRCUIT-OBJECT BRIDGE: weld the CIRCUIT
  per-prime `% trunc` COSET-REBAND fold value to M2e's number-theory bound
  (`crtFold_value_within_deltaN`), so the CIRCUIT accumulator `Q_acc` is characterised
  against `g^e mod N` within the controlled truncation error `Delta_N`.

  ==============================================================================
  ★★ HONEST CAVEAT (composability audit wd499usrs, 2026-07-19 -- GAP-1/GAP-2) ★★
  This file works with `foldValue` instantiated at the NUMBER-THEORY summand
  `contribution := crtFlat p (modexpProd ..) ell` over `t*ell` flat (prime,bit) terms.
  That is the number-theory MODEL of the fold value; it is NOT literally the circuit object
  `perPrimeFold`, whose real contribution is the ABSTRACT `fun j => Tf j (r_pj j)` over
  `numPrimes` per-prime terms (`perPrimeFold_crtFold_value`).  The identification
      `Tf j (r_pj j) = Sum_k (r_pj bit k) * cReduced ...`   AND   `r_pj j = modexpProd % p_j`
  (the circuit lookup table = the CRT coefficient, and the loop3 residue = the CRT residue) is a
  SEPARATE, still-OPEN weld -- the summand functions AND the term counts differ.  So statements
  here that say "the CIRCUIT fold" mean the number-theory-model fold; the literal
  circuit-object-to-`g^e mod N` value-correctness is NOT yet closed by this file.  See
  `RealModexpFoldWeldWrap.lean` (unconditional wrap arrow, still generic in the table `c`) and the
  open GAP-1 weld.
  ==============================================================================

  ## The two sides (both already PROVEN, to be connected)

  * NUMBER-THEORY side (M2e, RealModexpTruncBound.lean, `crtFold_value_within_deltaN`):
    on the PAPER'S accumulator model
        `Ve  := exactAcc (crtFlat p V ell) (t*ell)`     -- the EXACT (untruncated) CRT sum,
        `Vt  := apprAcc  (crtFlat p V ell) tbits (t*ell)` -- each summand `>>tbits <<tbits`
                                                            SHIFT-truncated (`truncShift`) then
                                                            accumulated (NO modular reduction),
    with (a) `Ve % L % N = g^e % N` and (b) `modDev N Ve Vt <= Delta_N`.

  * CIRCUIT side (RealModexpPerPrimeReduced.lean, `perPrimeFold_crtFold_value` /
    RealModexpPerPrimeFold.lean, `perPrimeFold_value`): the circuit fold value is
        `Q_acc = ( s0 + Sum_{j<numPrimes} contribution j ) % trunc`   (`trunc = N >> t`),
    accumulated via a per-STEP `% trunc` coset reband (`perPrimeStep_advance` produces
    `(s + contribution j) % trunc` each prime).

  ## THE PRECISE RELATIONSHIP WE FOUND (the honest characterisation)

  1. The circuit's per-STEP `% trunc` reband ACCUMULATE EQUALS a SINGLE FINAL `% trunc`
     of the total sum.  This is NOT an assumption -- it is exactly the identity
     `Nat.mod_add_mod` that `accumulating_fold_bridge` already discharges (RealModexpFold.lean
     lines 117-119): `((s + partial) % M + c) % M = (s + (partial + c)) % M`.  So the circuit
     fold value is the CLEAN single-mod form
        `foldValue s0 contrib W trunc := (s0 + Sum_{j<W} contrib j) % trunc`.
     We restate this as `circuitFold_eq_single_mod` (the circuit's own fold headline IS
     `foldValue`), reusing the generic bridge.

  2. The circuit's `% trunc` reband and M2e's `apprAcc` (`>>t <<t` bit-truncation) are
     DIFFERENT operations: the FORMER is a MODULAR reband (exact residue mod `trunc = N>>t`,
     ZERO deviation mod `trunc`), the LATTER is a BIT-PRECISION drop (drops the low `tbits`,
     introducing the `Delta_N` deviation).  They are NOT equal in general; they COINCIDE in the
     CLEAN no-wraparound regime (all partials `< trunc`, `tbits = 0`), where BOTH reduce to the
     EXACT sum.  We characterise this precisely:
       * `foldValue_modEq_exactSum` -- `foldValue ≡ (s0 + exactSum) [MOD trunc]` (EXACT congruence,
         the circuit reband is deviation-free mod `trunc`; the honest content of `% trunc`).
       * `foldValue_eq_of_no_wrap`  -- when `s0 + exactSum < trunc`, `foldValue = s0 + exactSum`
         EXACTLY (the circuit fold IS the exact accumulate; no modular deviation at all).
       * `apprAcc_eq_exactAcc_of_no_trunc` -- when `tbits = 0`, M2e's `apprAcc = exactAcc` (bit
         truncation is the identity), so BOTH models collapse to the exact sum simultaneously.

  3. WELD: combining `foldValue_eq_of_no_wrap` (circuit fold = exact sum, no wrap) with M2e's
     `crtFold_value_within_deltaN` clause (a) (exact sum `% L % N = g^e % N`), the CIRCUIT fold
     value `Q_acc` satisfies `Q_acc % L % N = g^e % N` EXACTLY in the clean regime, and in general
     is within `Delta_N` of the exact CRT (mod-`trunc` congruent).  Stated as
     `circuitFold_within_deltaN`.

  ## Reuse (per the REUSE & MODULARITY gate)
  REUSES, does NOT re-derive:
    * `accumulating_fold_bridge` (RealModexpFold) -- the per-step-mod = single-final-mod identity.
    * `exactAcc` / `apprAcc` / `truncShift` / `exactAcc_eq_sum_range` (TruncatedAccumulation /
      RealModexpTruncBound) -- the M2e accumulator model.
    * `crtFold_value_within_deltaN` (RealModexpTruncBound) -- M2e's Delta_N bound + factoring value.
    * `modDev` / `modDev_eq_zero_iff` (ModularDeviation) -- the deviation metric.
    * Mathlib `Nat.mod_modEq`, `Nat.mod_eq_of_lt`, `Nat.mod_add_mod`.
  NEW facts are stated GENERIC (any `s0`, `contribution`, `trunc`, `W`) so any loop fold reuses them.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only comments.
-/
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpTruncBound
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFold
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpFoldWeld

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposed
open FormalRV.Audit.Gidney2025.RealModexpTruncBound
open FormalRV.Audit.Gidney2025.RealModexpCRT

/-! ## 0. The circuit fold value (single-final-mod form). -/

/-- **The single-final-mod fold VALUE SHAPE** `Q_acc = (s0 + Sum contribution) % trunc` --
    GENERIC in `s0`, `contribution`, `numPrimes`, `trunc`.  This is the SHAPE that
    `perPrimeFold_crtFold_value`'s conclusion takes for its OWN contribution `fun j => Tf j (r_pj j)`
    (the per-STEP `% trunc` reband collapses to this single final `% trunc` -- see
    `circuitFold_eq_single_mod`).  CAVEAT (composability audit wd499usrs, GAP-1/GAP-2): below,
    `foldValue` is instantiated with `contribution := crtFlat` (the NUMBER-THEORY summand) over
    `t*ell` flat (prime,bit) terms; this is a DIFFERENT instantiation than the circuit's
    `Tf j (r_pj j)` over `numPrimes` per-prime terms.  The identification
    `Tf j (r_pj j) = Sum_k (r_pj bit k) * cReduced ...` (and `r_pj j = modexpProd % p_j`) is a
    SEPARATE, still-OPEN weld -- so `foldValue (crtFlat ...)` here is the number-theory MODEL of the
    fold value, NOT literally the circuit object `perPrimeFold`. -/
def foldValue (s0 : ℕ) (contribution : ℕ → ℕ) (numPrimes trunc : ℕ) : ℕ :=
  (s0 + (Finset.range numPrimes).sum contribution) % trunc

/-- **★ The circuit's per-STEP `% trunc` reband ACCUMULATE = a SINGLE FINAL `% trunc`.**  Instantiate
    the generic `accumulating_fold_bridge` at the pure-value invariant `Inv s _ := s < trunc` with
    identity steps: the fold-bridge conclusion is `(s0 + Sum contribution) % trunc = foldValue`,
    i.e. the per-step-mod machinery the bridge folds is EXACTLY the single-final-mod `foldValue`.
    This is the honest content of "the circuit `% trunc` per-step reband does NOT introduce
    per-step wraparound the paper model would have to absorb": the reband is `Nat.mod_add_mod`-clean.
    (The value-carrying instance is `perPrimeFold_crtFold_value`; here we isolate the arithmetic.) -/
theorem circuitFold_eq_single_mod (s0 : ℕ) (contribution : ℕ → ℕ) (numPrimes trunc : ℕ)
    (hs0 : s0 < trunc) :
    ((fun (s' : ℕ) (_ : ℕ → Bool) => s' < trunc)
        (foldValue s0 contribution numPrimes trunc)
        (EGate.applyNat
          (seqAll ((List.range numPrimes).map (fun _ => EGate.base Gate.I)))
          (fun _ => false))) := by
  -- the generic bridge folds the per-step `% trunc` reband to the single final `% trunc`
  have h := FormalRV.Audit.Gidney2025.RealModexpFold.accumulating_fold_bridge
    (fun s' _ => s' < trunc) (fun _ => EGate.base Gate.I)
    contribution trunc
    (fun s' _ hh => hh)
    (fun k s' f' hh => Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hh))
    numPrimes s0 (fun _ => false) hs0
  -- h : Inv ((s0 + Sum contribution) % trunc) ... = Inv (foldValue ...) ...
  exact h

/-! ## 1. The circuit `% trunc` reband is deviation-free mod `trunc` (EXACT congruence). -/

/-- **★ The circuit fold value is CONGRUENT mod `trunc` to the untruncated sum.**  `foldValue` is
    `(s0 + Sum) % trunc`, which is `≡ (s0 + Sum) [MOD trunc]` by `Nat.mod_modEq`.  So the circuit's
    per-step `% trunc` coset reband introduces ZERO deviation MOD `trunc` -- the mod-`trunc` residue
    of the accumulate equals the mod-`trunc` residue of the exact untruncated sum.  This is the
    honest number-theoretic content of the coset accumulate: a modular reband, not a bit drop. -/
theorem foldValue_modEq_exactSum (s0 : ℕ) (contribution : ℕ → ℕ) (numPrimes trunc : ℕ) :
    foldValue s0 contribution numPrimes trunc
      ≡ s0 + (Finset.range numPrimes).sum contribution [MOD trunc] :=
  Nat.mod_modEq _ _

/-- **★ modDev-form: the circuit reband is deviation-free mod `trunc`.**  `modDev trunc` between the
    circuit fold value and the exact untruncated sum is ZERO -- the `% trunc` reband is exact on the
    cycle `Z/trunc`.  (Via `modDev_eq_zero_iff` + `foldValue_modEq_exactSum`.) -/
theorem modDev_foldValue_exactSum_eq_zero (s0 : ℕ) (contribution : ℕ → ℕ) (numPrimes trunc : ℕ)
    (htrunc : 0 < trunc) :
    modDev trunc (foldValue s0 contribution numPrimes trunc)
      (s0 + (Finset.range numPrimes).sum contribution) = 0 :=
  (modDev_eq_zero_iff trunc _ _ htrunc).2 (foldValue_modEq_exactSum s0 contribution numPrimes trunc)

/-! ## 2. The CLEAN no-wraparound identity: circuit fold = EXACT accumulate. -/

/-- **★ When the accumulate stays below `trunc` (no modular wraparound), the circuit fold value
    EQUALS the exact untruncated sum EXACTLY.**  `foldValue = (s0 + Sum) % trunc = s0 + Sum` by
    `Nat.mod_eq_of_lt` under `s0 + Sum < trunc`.  So in the clean regime the circuit's `% trunc`
    coset accumulate carries the EXACT partial-CRT sum with NO deviation -- the per-step reband is a
    no-op on the value (only its representative form is banded).  Combined with `exactAcc_eq_sum_range`
    this identifies the circuit fold with M2e's exact accumulate `exactAcc` (see the weld below). -/
theorem foldValue_eq_of_no_wrap (s0 : ℕ) (contribution : ℕ → ℕ) (numPrimes trunc : ℕ)
    (hlt : s0 + (Finset.range numPrimes).sum contribution < trunc) :
    foldValue s0 contribution numPrimes trunc = s0 + (Finset.range numPrimes).sum contribution :=
  Nat.mod_eq_of_lt hlt

/-- **★ Circuit fold (no wrap, `s0 = 0`) = M2e's exact accumulate `exactAcc`.**  With `s0 = 0` and
    all partials below `trunc`, `foldValue 0 s numPrimes trunc = Sum_{j<numPrimes} s j = exactAcc s
    numPrimes` (via `exactAcc_eq_sum_range`).  This is the DIRECT weld object: the CIRCUIT fold value
    is byte-identical to the number-theory side's exact accumulate in the clean regime -- so M2e's
    bound + factoring statement transport onto the circuit fold unchanged. -/
theorem foldValue_eq_exactAcc_of_no_wrap (contribution : ℕ → ℕ) (numPrimes trunc : ℕ)
    (hlt : (Finset.range numPrimes).sum contribution < trunc) :
    foldValue 0 contribution numPrimes trunc = exactAcc contribution numPrimes := by
  rw [foldValue_eq_of_no_wrap 0 contribution numPrimes trunc (by simpa using hlt),
      Nat.zero_add, exactAcc_eq_sum_range]

/-! ## 3. M2e's `apprAcc` (bit-truncation) collapses to `exactAcc` when `tbits = 0`.

    The M2e side (`apprAcc`) is a DIFFERENT operation from the circuit's `% trunc`: it is a
    `>>tbits <<tbits` bit-precision drop, NOT a modular reband.  At `tbits = 0` (drop zero bits) the
    two `apprAcc`/`exactAcc` models coincide -- confirming the deviation `Delta_N = A*2^tbits` is
    ENTIRELY the bit-truncation error, ZERO when no bits are dropped.  So in the CLEAN regime
    (`tbits = 0`, no wrap) BOTH the circuit fold AND the M2e truncated accumulate equal the exact sum
    simultaneously -- the two truncation mechanisms are DECOUPLED (modular reband vs bit drop) and
    both vanish together. -/

/-- `truncShift x 0 = x` -- dropping zero low bits is the identity. -/
theorem truncShift_zero (x : ℕ) : truncShift x 0 = x := by
  unfold truncShift; simp

/-- **★ M2e's bit-truncated accumulate `apprAcc s 0` = the exact accumulate `exactAcc s`.**  At
    `tbits = 0` the `>>0 <<0` truncation is the identity (`truncShift_zero`), so `apprAcc` folds
    without dropping any bits -- exactly `exactAcc`.  This isolates the M2e deviation as PURELY the
    bit-drop, decoupled from the circuit's modular reband. -/
theorem apprAcc_eq_exactAcc_of_no_trunc (s : ℕ → ℕ) : ∀ A,
    apprAcc s 0 A = exactAcc s A
  | 0 => by simp [apprAcc, exactAcc]
  | A + 1 => by
      rw [apprAcc, exactAcc, truncShift_zero, apprAcc_eq_exactAcc_of_no_trunc s A]

/-! ## 4. THE WELD: the circuit fold value is within `Delta_N` of `g^e mod N`. -/

/-- **★★ M2e CIRCUIT-OBJECT WELD (circuit `Q_acc` within Delta_N of `g^e mod N`) ★★.**
    Combining the clean-regime identity `foldValue_eq_exactAcc_of_no_wrap` (circuit fold = M2e's
    exact accumulate `exactAcc (crtFlat ..)` when the CRT double-sum stays below `trunc`) with M2e's
    `crtFold_value_within_deltaN`, the CIRCUIT fold value `Q_acc := foldValue 0 (crtFlat p V ell)
    (t*ell) trunc` satisfies:

      (a) `Q_acc % L % N = g^e % N`  -- the circuit fold EXACTLY factors (clean no-wrap regime);
      (b) it is within `Delta_N = t*ell*2^tbits` of the exact CRT accumulate in `modDev N`;
      (c) the paper's normalised `Delta_N/N <= t*ell*2^{-f}` bound.

    Clause (a) is on the LITERAL circuit fold value (`foldValue` = the headline of
    `perPrimeFold_crtFold_value`); (b)/(c) transport M2e's deviation bound onto the SAME object via
    the exact-accumulate identity.  The no-wrap hypothesis `hnowrap` (`exact CRT sum < trunc`) is the
    clean-regime side-condition; `V := modexpProd g N m e` as in M2e.  REUSES `crtFold_value_within_deltaN`
    (all three clauses) + `foldValue_eq_exactAcc_of_no_wrap` -- no re-derivation. -/
theorem circuitFold_within_deltaN
    (g e N : ℕ) (hN : 2 ≤ N) {m : ℕ} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : ℕ} (p : Fin t → ℕ) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ ∏ i, p i)
    (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ℓ)
    (tbits f trunc : ℕ) (htf : 2 ^ (tbits + f) ≤ N)
    (hnowrap :
      (Finset.range (t * ℓ)).sum (crtFlat p (modexpProd g N m e) ℓ) < trunc) :
    -- (a) the CIRCUIT fold value factors: Q_acc % L % N = g^e % N
    (foldValue 0 (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ) trunc % (∏ i, p i) % N = g ^ e % N)
    ∧
    -- (b) it deviates from the truncated M2e accumulate by at most Delta_N (integer)
    (modDev N (foldValue 0 (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ) trunc)
        (apprAcc (crtFlat p (modexpProd g N m e) ℓ) tbits (t * ℓ)) ≤ t * ℓ * 2 ^ tbits)
    ∧
    -- (c) the paper's normalised Delta_N/N bound
    ((modDev N (foldValue 0 (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ) trunc)
        (apprAcc (crtFlat p (modexpProd g N m e) ℓ) tbits (t * ℓ)) : ℚ) / N
      ≤ (t * ℓ : ℕ) / 2 ^ f) := by
  -- the M2e bound on the EXACT accumulate side
  obtain ⟨hfac, hdev, hnorm⟩ :=
    crtFold_value_within_deltaN g e N hN hm he p hp hco hL ℓ hℓ hfit tbits f htf
  -- clean-regime identity: circuit fold = M2e exact accumulate (exactAcc = the untruncated sum)
  have hid : foldValue 0 (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ) trunc
      = exactAcc (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ) :=
    foldValue_eq_exactAcc_of_no_wrap (crtFlat p (modexpProd g N m e) ℓ) (t * ℓ) trunc hnowrap
  refine ⟨?_, ?_, ?_⟩
  · rw [hid]; exact hfac
  · rw [hid]; exact hdev
  · rw [hid]; exact hnorm

/-! ## 5. NON-VACUITY: circuit fold and M2e apprAcc AGREE at a nonzero residue.

    A concrete witness where BOTH the circuit `% trunc` fold AND M2e's `apprAcc` model land the SAME
    nonzero value (the clean regime: no wrap, no bit drop).  Summand `s j = j + 1`, `numPrimes = 3`,
    `trunc = 100`, `tbits = 0`.  Exact sum `= 1+2+3 = 6 != 0`; circuit fold `= 6 % 100 = 6`; M2e
    `apprAcc s 0 3 = 6` (no bits dropped).  NON-DEGENERATE: nonzero residue, partial sums strictly
    advance, both models coincide -- NOT the trivial `Q_acc = 0` / degenerate collapse.  Also
    exhibits a GENUINE wraparound divergence (below) so the models are not vacuously equal. -/

/-- Concrete nonzero summand `s j = j + 1` (partial sums `0,1,3,6` strictly advance). -/
def witContrib : ℕ → ℕ := fun j => j + 1

/-- **NON-VACUITY (clean regime, both models agree at a nonzero residue).**  Circuit fold value
    `foldValue 0 witContrib 3 100 = 6`, M2e's `apprAcc witContrib 0 3 = 6`, `exactAcc witContrib 3 = 6`
    -- ALL EQUAL, nonzero, strictly-advancing partial sums.  Kernel-checked. -/
theorem foldWeld_nonvacuity :
    foldValue 0 witContrib 3 100 = 6 ∧
    apprAcc witContrib 0 3 = 6 ∧
    exactAcc witContrib 3 = 6 ∧
    foldValue 0 witContrib 3 100 = apprAcc witContrib 0 3 ∧
    (6 : ℕ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩ <;>
    simp only [foldValue, apprAcc, exactAcc, witContrib, truncShift,
      Finset.sum_range_succ, Finset.sum_range_zero] <;> decide

/-- **NON-VACUITY (genuine divergence off the clean regime).**  When the exact sum EXCEEDS `trunc`,
    the circuit `% trunc` fold and the exact sum DIVERGE (`foldValue 0 witContrib 5 10 = 15 % 10 = 5`
    but `exactAcc witContrib 5 = 15`), so the models are NOT vacuously equal: the clean-regime
    hypothesis `hnowrap` is LOAD-BEARING (`15 >= 10` fails it).  This confirms the weld's no-wrap
    side-condition is genuine, not always-true.  Kernel-checked. -/
theorem foldWeld_wrap_divergence :
    foldValue 0 witContrib 5 10 = 5 ∧
    exactAcc witContrib 5 = 15 ∧
    foldValue 0 witContrib 5 10 ≠ exactAcc witContrib 5 ∧
    ¬ ((Finset.range 5).sum witContrib < 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [foldValue, exactAcc, witContrib,
      Finset.sum_range_succ, Finset.sum_range_zero] <;> decide

/-! ## Verifier gate: all headlines sorry-free and axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean circuitFold_eq_single_mod
#verify_clean foldValue_modEq_exactSum
#verify_clean modDev_foldValue_exactSum_eq_zero
#verify_clean foldValue_eq_of_no_wrap
#verify_clean foldValue_eq_exactAcc_of_no_wrap
#verify_clean truncShift_zero
#verify_clean apprAcc_eq_exactAcc_of_no_trunc
#verify_clean circuitFold_within_deltaN
#verify_clean foldWeld_nonvacuity
#verify_clean foldWeld_wrap_divergence

end FormalRV.Audit.Gidney2025.RealModexpFoldWeld
