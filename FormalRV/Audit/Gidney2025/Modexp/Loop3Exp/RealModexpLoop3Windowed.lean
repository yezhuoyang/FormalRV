/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed
  ==============================================================================
  ASSEMBLY (Gidney 2025, arXiv:2505.15917, technique B): the paper-faithful
  MEASURED windowed modular EXPONENTIATION loop3, built on the DE-RISKED
  per-window step `RealModexpLoop3WindowedStep.measSelMul`.

  This file assembles the verified spike into the exponentiation value core:

    P1  hsel DISCHARGED PHYSICALLY.  A syntactic DOUBLE-COPY word
        `concatExpWord` packs the exponent-window value `vExp` into the HIGH
        `wE` address bits of EVERY mul-window and the multiplicand digit into the
        LOW `wM` bits, so the spike hypothesis `hsel` (every window's high split
        selects the SAME `vExp`) becomes a PROVEN frame fact of the wiring, not a
        hypothesis.  `measSelMulWired_value` re-states the spike value law with
        `hsel` discharged.

    P2  THE MULTIPLICATIVE EXPONENT FOLD + DIGIT COLLAPSE (the value core).
        The classical accumulator `expProdFold` folds the window-selected multiply
        over the exponent windows `k < M`, step `k` multiplying by
        `mSel_k = g_p^(v_k * (2^w3)^k) mod p` where `v_k = window w3 S k`; the
        digit-collapse `expProdFold ... = g_p^S mod p` regroups the product of
        per-window powers back to `g_p^(Sum_k v_k*(2^w3)^k) = g_p^S` exactly as
        `WindowedArith.windowed_exp_modProduct`.  The per-step QUANTUM value law is
        `measSelMulWired_value`.

    P3  THE COUNT on the windowed object's OWN `EGate.toffoli`, reported HONESTLY
        against the count-model's loop3 body/startup contribution.

  HONEST-STOP boundary (named precisely in P2): the spike `measSelMul_value`
  delivers the accumulator VALUE (`decodeAccOf` of the output), NOT the full
  output STATE shape (`ModNMulReady`-style).  Threading the quantum fold IN PLACE
  -- so step `k+1`'s multiplicand is step `k`'s product -- needs the swap-back
  and full state-restoration of `windowedModNMulInPlace`, which the measured spike
  does not (yet) provide.  So the multi-step QUANTUM fold is delivered at the
  VALUE-and-collapse level (classical accumulator + per-step quantum value law +
  digit collapse to `g_p^S`), and the full state-threaded quantum object is the
  named follow-on.  See `expProdFold_collapse` and the report text.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments (Lean unicode operators in code are fine).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3WindowedStep
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpConnected

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedArith
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop3WindowedStep

/-============================================================================
  PART 1 -- DISCHARGE `hsel` PHYSICALLY (the double-copy word).

  The spike step `measSelMul p wM w bits mulNumWin mFam` reads, at each mul-window
  `l < mulNumWin`, the width-`w` window `window w s l` of the concatenated input
  word `s`, and splits it at `2^wM` into a LOW mul-digit and a HIGH exponent
  split.  Its value law `measSelMul_value` carries the hypothesis

      hsel : forall l < mulNumWin, mFam (window w s l / 2^wM) = mFam vExp,

  i.e. every window's HIGH split delivers the SAME exponent value `vExp` selecting
  the same multiplier.  This is the ADDRESS WIRING of technique B: the exponent
  register feeds every mul-window's high `wE` address bits (via T-free CX, exactly
  `WindowedCircuit.copyWindowAt` in `expWindowStepOf`).

  We realise this wiring at the WORD level: `concatExpWord w wM vExp mulNumWin dig`
  is the width-`w * mulNumWin` word whose window `l` is `dig l + 2^wM * vExp`
  (low mul-digit `dig l`, high exponent `vExp`).  Then `window w (that word) l`
  splits (via `address_concat`) so its high part is EXACTLY `vExp` -- making `hsel`
  a PROVEN consequence of the wiring, for ANY `mFam`.
============================================================================-/

/-- **The double-copy (concatenated exponent-tagged) word.**  Window `l` carries
    the mul-digit `dig l` in the low `wM` bits and the exponent value `vExp` in the
    high `wE = w - wM` bits: window `l = dig l + 2^wM * vExp`.  Assembled by the
    base-`2^w` positional sum over the `mulNumWin` windows.  This is the word the
    technique-B double copy (mul-window into low address bits, exponent window into
    high address bits) produces before the lookup. -/
def concatExpWord (w wM vExp mulNumWin : Nat) (dig : Nat → Nat) : Nat :=
  ∑ l ∈ Finset.range mulNumWin, (dig l + 2 ^ wM * vExp) * (2 ^ w) ^ l

/-- **Positional low-part bound.**  A base-`2^w` positional value on `k` digits (each
    `< 2^w`) is `< (2^w)^k`.  (Standard digit-sum bound; used to kill the low part in
    the window read-back.) -/
theorem digit_sum_lt (w : Nat) (d : Nat → Nat) (hd : ∀ l, d l < 2 ^ w) :
    ∀ k, (∑ l ∈ Finset.range k, d l * (2 ^ w) ^ l) < (2 ^ w) ^ k := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  intro k
  induction k with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hdj : d j < 2 ^ w := hd j
      have hpj : 0 < (2 ^ w) ^ j := pow_pos hpos j
      calc (∑ l ∈ Finset.range j, d l * (2 ^ w) ^ l) + d j * (2 ^ w) ^ j
          < (2 ^ w) ^ j + d j * (2 ^ w) ^ j := by omega
        _ = (d j + 1) * (2 ^ w) ^ j := by ring
        _ ≤ (2 ^ w) * (2 ^ w) ^ j := Nat.mul_le_mul_right _ (by omega)
        _ = (2 ^ w) ^ j * (2 ^ w) := by ring

/-- **Positional read-back (general).**  The `k`-th width-`w` window of a base-`2^w`
    positional digit sum is the `k`-th digit, provided every digit `d l < 2^w` and
    `k < n`.  (`window w (Sum_{l<n} d l * (2^w)^l) k = d k`.)  Splits the sum at `k`
    into low part `< (2^w)^k` (killed by `/ (2^w)^k`), the digit `d k`, and a high
    tail divisible by `(2^w)^(k+1)` (killed by `% 2^w`). -/
theorem window_digit_sum (w n : Nat) (d : Nat → Nat)
    (hd : ∀ l, d l < 2 ^ w) (k : Nat) (hk : k < n) :
    window w (∑ l ∈ Finset.range n, d l * (2 ^ w) ^ l) k = d k := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  -- Split range n = range k ∪ {k} ∪ Ico (k+1) n.
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), Finset.sum_range_succ]
  set lo := ∑ l ∈ Finset.range k, d l * (2 ^ w) ^ l with hlo
  set hi := ∑ l ∈ Finset.Ico (k + 1) n, d l * (2 ^ w) ^ l with hhi
  have hlo_lt : lo < (2 ^ w) ^ k := by rw [hlo]; exact digit_sum_lt w d hd k
  -- hi is divisible by (2^w)^(k+1).
  have hhi_dvd : (2 ^ w) ^ (k + 1) ∣ hi := by
    rw [hhi]
    apply Finset.dvd_sum
    intro l hlmem
    rw [Finset.mem_Ico] at hlmem
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  unfold window
  obtain ⟨c, hc⟩ := hhi_dvd
  rw [hc]
  have hpk : 0 < (2 ^ w) ^ k := pow_pos hpos k
  -- Rewrite the whole numerator as lo + ((d k + 2^w * c) * (2^w)^k)  (the `a + b*c` shape).
  have hnum : lo + d k * (2 ^ w) ^ k + (2 ^ w) ^ (k + 1) * c
      = lo + (d k + 2 ^ w * c) * (2 ^ w) ^ k := by
    rw [pow_succ]; ring
  rw [hnum, Nat.add_mul_div_right _ _ hpk, Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd k)]

/-- **Window read-back of the double-copy word.**  If each low digit `dig l < 2^wM`
    and the whole per-window word `dig l + 2^wM * vExp < 2^w` (the exponent value
    fits in the high `wE` bits), then `window w (concatExpWord ...) l` is EXACTLY
    the per-window word `dig l + 2^wM * vExp`.  (Positional read-back: `window` of a
    base-`2^w` digit sum is the digit, `WindowedArith.window` of a padded sum.) -/
theorem window_concatExpWord (w wM vExp mulNumWin : Nat) (dig : Nat → Nat)
    (hdig : ∀ l, dig l + 2 ^ wM * vExp < 2 ^ w) (l : Nat) (hl : l < mulNumWin) :
    window w (concatExpWord w wM vExp mulNumWin dig) l = dig l + 2 ^ wM * vExp := by
  unfold concatExpWord
  exact window_digit_sum w mulNumWin (fun l => dig l + 2 ^ wM * vExp) hdig l hl

/-- **`hsel` DISCHARGED.**  On the double-copy word, every mul-window's HIGH split
    is EXACTLY `vExp`, so for ANY selected-multiplier family `mFam`,
    `mFam (window w s l / 2^wM) = mFam vExp`.  This is the physical address wiring
    turned into a proven frame fact -- the spike hypothesis is now a THEOREM. -/
theorem concatExpWord_hsel (w wM vExp mulNumWin : Nat) (dig : Nat → Nat)
    (hdig : ∀ l, dig l + 2 ^ wM * vExp < 2 ^ w)
    (hlow : ∀ l, dig l < 2 ^ wM) (mFam : Nat → Nat) :
    ∀ l, l < mulNumWin →
      mFam (window w (concatExpWord w wM vExp mulNumWin dig) l / 2 ^ wM) = mFam vExp := by
  intro l hl
  rw [window_concatExpWord w wM vExp mulNumWin dig hdig l hl]
  -- (dig l + 2^wM * vExp) / 2^wM = vExp   since dig l < 2^wM.
  have hsplit := WindowedArith.address_concat wM vExp (dig l) (hlow l)
  rw [show vExp * 2 ^ wM + dig l = dig l + 2 ^ wM * vExp by ring] at hsplit
  rw [hsplit.1]

/-- The double-copy word fits the fold width: `concatExpWord < 2^(w * mulNumWin)`
    (each per-window word `< 2^w`, so the base-`2^w` positional sum is bounded). -/
theorem concatExpWord_lt (w wM vExp mulNumWin : Nat) (dig : Nat → Nat)
    (hdig : ∀ l, dig l + 2 ^ wM * vExp < 2 ^ w) :
    concatExpWord w wM vExp mulNumWin dig < 2 ^ (w * mulNumWin) := by
  unfold concatExpWord
  have h := digit_sum_lt w (fun l => dig l + 2 ^ wM * vExp) hdig mulNumWin
  have he : ((2 : Nat) ^ w) ^ mulNumWin = 2 ^ (w * mulNumWin) := by
    rw [← pow_mul]
  rwa [he] at h

/-- The low mul-digit read off each window of the double-copy word is exactly `dig l`
    (the low `wM` bits), since `dig l < 2^wM`. -/
theorem window_concatExpWord_low (w wM vExp mulNumWin : Nat) (dig : Nat → Nat)
    (hdig : ∀ l, dig l + 2 ^ wM * vExp < 2 ^ w) (hlow : ∀ l, dig l < 2 ^ wM)
    (l : Nat) (hl : l < mulNumWin) :
    window w (concatExpWord w wM vExp mulNumWin dig) l % 2 ^ wM = dig l := by
  rw [window_concatExpWord w wM vExp mulNumWin dig hdig l hl]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlow l)]

/-============================================================================
  PART 1b -- `measSelMulWired_value`: the spike value law with `hsel` DISCHARGED.

  Feeding the double-copy word `concatExpWord w wM vExp mulNumWin dig` as the
  concatenated input `s`, the spike hypothesis `hsel` is now a THEOREM
  (`concatExpWord_hsel`), so the MEASURED window-value-selected multiply's
  accumulator lands at `(mFam vExp * sMul) % p` UNCONDITIONALLY on the wiring,
  where `sMul = Sum_l dig l * (2^wM)^l` is the multiplicand recomposed from the
  LOW mul-digits -- exactly what the paper's technique-B double copy realises.
============================================================================-/

/-- **`hsel` DISCHARGED into the value law.**  On the clean product input carrying
    the double-copy word `concatExpWord w wM vExp mulNumWin dig` (exponent value
    `vExp` in the HIGH `wE` bits of every window, mul-digit `dig l` in the LOW `wM`
    bits), the MEASURED window-value-selected modular multiply lands the accumulator
    at

        (mFam vExp * (Sum_l dig l * (2^wM)^l)) % p,

    the multiplier `mFam vExp` RUNTIME-SELECTED by the exponent value wired into
    every window's high address bits -- NO `hsel` hypothesis (it is discharged by
    the wiring `concatExpWord_hsel`). -/
theorem measSelMulWired_value (p wM w bits mulNumWin vExp : Nat) (mFam : Nat → Nat)
    (dig : Nat → Nat)
    (hw : 0 < w) (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hdig : ∀ l, dig l + 2 ^ wM * vExp < 2 ^ w) (hlow : ∀ l, dig l < 2 ^ wM) :
    decodeAccOf cuccaroAdder
        (EGate.applyNat (measSelMul p wM w bits mulNumWin mFam)
          (mulInputOf cuccaroAdder w bits mulNumWin
            (concatExpWord w wM vExp mulNumWin dig))) (1 + 2 * w) bits
      = (mFam vExp *
          (∑ l ∈ Finset.range mulNumWin, dig l * (2 ^ wM) ^ l)) % p := by
  rw [measSelMul_value p wM w bits mulNumWin
        (concatExpWord w wM vExp mulNumWin dig) vExp mFam
        hw hp hp2 (concatExpWord_lt w wM vExp mulNumWin dig hdig)
        (concatExpWord_hsel w wM vExp mulNumWin dig hdig hlow mFam)]
  -- Replace the reconstructed multiplicand's low mul-digits by `dig l`.
  have hsum : (∑ l ∈ Finset.range mulNumWin,
        (window w (concatExpWord w wM vExp mulNumWin dig) l % 2 ^ wM) * (2 ^ wM) ^ l)
      = ∑ l ∈ Finset.range mulNumWin, dig l * (2 ^ wM) ^ l :=
    Finset.sum_congr rfl (fun l hl => by
      rw [window_concatExpWord_low w wM vExp mulNumWin dig hdig hlow l (Finset.mem_range.mp hl)])
  rw [hsum]

/-============================================================================
  PART 2 -- THE MULTIPLICATIVE EXPONENT FOLD + DIGIT COLLAPSE (the value core).

  The window-selected multiply of P1 multiplies the accumulator by a multiplier
  SELECTED at runtime by an exponent window.  The loop3 exponentiation folds this
  over the exponent windows `k < M`: step `k` multiplies by

      mSel_k = g_p^(v_k * (2^w3)^k) mod p,   v_k = window w3 S k

  (the paper's per-exponent-window partial multiplier), and the digit-collapse

      Prod_{k<M} g_p^(v_k * (2^w3)^k) = g_p^(Sum_k v_k*(2^w3)^k) = g_p^S mod p

  regroups the product of per-window powers back to `g_p^S` -- EXACTLY the
  base-`2^w3` digit expansion of the reduced exponent `S`, via
  `WindowedArith.windowed_exp_modProduct`.

  We deliver the VALUE core: the classical multiplicative accumulator
  `expProdFold` (the multiplier at step k is the paper's window multiplier),
  proven `= g_p^S mod p` on the digit expansion, whose per-step multiply is the
  QUANTUM window-selected multiply `measSelMulWired_value` of P1.  This is the
  additive-`accumulating_fold_bridge`'s MULTIPLICATIVE analogue.

  HONEST-STOP (state-threaded quantum fold): the spike `measSelMul_value` gives the
  accumulator VALUE only, not the full output STATE shape, so composing the
  per-step quantum law into a single multi-step quantum object needs the in-place
  swap-back / state restoration of `windowedModNMulInPlace` on the MEASURED track
  (the multiplicand for step k+1 must be the running product of step k, live).  We
  provide the value fold + collapse and the per-step quantum law; the state-threaded
  measured object is the named follow-on.
============================================================================-/

/-- **The per-exponent-window selected multiplier** (paper technique B):
    `mSel g_p w3 S k = g_p^(window w3 S k * (2^w3)^k) mod p` -- the multiplier the
    window-selected lookup applies at exponent window `k`, chosen by the window value
    `v_k = window w3 S k`. -/
def mSel (p g_p w3 S k : Nat) : Nat := g_p ^ (window w3 S k * (2 ^ w3) ^ k) % p

/-- **The multiplicative exponent-fold accumulator.**  Step `k` multiplies the running
    product by the window-selected multiplier `mSel k`, reduced mod `p`.  The
    MULTIPLICATIVE analogue of the additive fold; mirrors `partialProd` / `expFold`
    with a WINDOW multiplier rather than a per-bit one. -/
def expProdFold (p g_p w3 S : Nat) : Nat → Nat
  | 0 => 1 % p
  | k + 1 => (mSel p g_p w3 S k * expProdFold p g_p w3 S k) % p

/-- Each partial product is `< p`. -/
theorem expProdFold_lt (p g_p w3 S : Nat) (hp : 1 < p) :
    ∀ n, expProdFold p g_p w3 S n < p
  | 0 => by rw [expProdFold]; exact Nat.mod_lt _ (by omega)
  | k + 1 => by rw [expProdFold]; exact Nat.mod_lt _ (by omega)

/-- **The fold = the product of per-window multipliers (mod `p`).**  Unfolding the
    accumulator gives the mod-`p` product of the `mSel k` over `k < n`.  (Pull each
    inner `% p` into a `Finset.prod_nat_mod`.) -/
theorem expProdFold_eq_prod (p g_p w3 S : Nat) (hp : 1 < p) :
    ∀ n, expProdFold p g_p w3 S n
      = (∏ k ∈ Finset.range n, mSel p g_p w3 S k) % p := by
  intro n
  induction n with
  | zero => simp [expProdFold]
  | succ m ih =>
      rw [expProdFold, ih, Finset.prod_range_succ, Nat.mul_mod, Nat.mod_mod,
          ← Nat.mul_mod, Nat.mul_comm]

/-- **DIGIT COLLAPSE (HEADLINE VALUE, classical).**  The multiplicative loop3 fold over
    all `M` exponent windows lands the accumulator at `g_p^S mod p`, the genuine
    modular exponentiation, provided the reduced exponent `S` fits in `M` width-`w3`
    windows (`S < (2^w3)^M`).  The product of the per-window multipliers
    `Prod_k g_p^(v_k * (2^w3)^k)` regroups to `g_p^(Sum_k v_k*(2^w3)^k) = g_p^S` by the
    base-`2^w3` digit expansion of `S` (`WindowedArith.windowed_exp_modProduct`). -/
theorem expProdFold_collapse (p g_p w3 S M : Nat) (hp : 1 < p)
    (hS : S < (2 ^ w3) ^ M) :
    expProdFold p g_p w3 S M = g_p ^ S % p := by
  rw [expProdFold_eq_prod p g_p w3 S hp M]
  -- Each `mSel k` is `g_p^(window w3 S k * (2^w3)^k) % p`; the mod-`p` product collapses.
  have hcollapse := WindowedArith.windowed_exp_modProduct w3 M g_p p S hS
  simp only [mSel]
  rw [← hcollapse]

/-============================================================================
  PART 2b -- ONE loop3 windowed step on the QUANTUM object, VALUE = one fold step.

  We connect the P1 quantum window-selected multiply (`measSelMulWired_value`) to
  the P2 classical multiplicative fold (`mSel`).  Instantiating the selected family
  at exponent window `k`,

      mFamAt g_p w3 k := fun v => g_p^(v * (2^w3)^k) mod p,

  so that `mFamAt g_p w3 k vExp = mSel k` when `vExp = window w3 S k`, the quantum
  step's accumulator lands EXACTLY at `(mSel k * runningProduct) mod p` -- ONE step
  of the classical exponent fold, executed on the object's OWN `EGate.applyNat`.
  This is the per-step quantum-value law that the state-threaded fold would iterate.
============================================================================-/

/-- The selected-multiplier family at exponent window `k`: reads the exponent value
    `v` (the high address bits) and returns the paper's window multiplier
    `g_p^(v * (2^w3)^k) mod p`.  Its selection at `v = window w3 S k` is `mSel k`. -/
def mFamAt (p g_p w3 k : Nat) : Nat → Nat := fun v => g_p ^ (v * (2 ^ w3) ^ k) % p

/-- `mFamAt` selected at the exponent window value `v_k = window w3 S k` is exactly
    the classical fold's per-window multiplier `mSel k`. -/
theorem mFamAt_eq_mSel (p g_p w3 S k : Nat) :
    mFamAt p g_p w3 k (window w3 S k) = mSel p g_p w3 S k := rfl

/-- **ONE loop3 WINDOWED STEP VALUE (quantum object, one fold step).**  On the clean
    product input carrying the double-copy word `concatExpWord w wM (window w3 S k) mulNumWin dig`
    (exponent value `v_k = window w3 S k` in the high `wE` bits of every mul-window,
    multiplicand digit `dig l` in the low `wM` bits), the MEASURED window-value-selected
    modular multiply with family `mFamAt g_p w3 k` lands the accumulator at

        (mSel k * (Sum_l dig l * (2^wM)^l)) mod p,

    ONE step of the classical multiplicative exponent fold (`mSel k` is the paper's
    per-window multiplier), on the object's OWN `EGate.applyNat` with `hsel` DISCHARGED
    by the wiring.  Threading the multiplicand `Sum_l dig l*(2^wM)^l = runningProduct`
    turns this into one iteration of `expProdFold`. -/
theorem rowLoop3WindowedStep_value (p g_p wM w bits mulNumWin w3 S k : Nat)
    (dig : Nat → Nat)
    (hw : 0 < w) (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hdig : ∀ l, dig l + 2 ^ wM * window w3 S k < 2 ^ w) (hlow : ∀ l, dig l < 2 ^ wM) :
    decodeAccOf cuccaroAdder
        (EGate.applyNat (measSelMul p wM w bits mulNumWin (mFamAt p g_p w3 k))
          (mulInputOf cuccaroAdder w bits mulNumWin
            (concatExpWord w wM (window w3 S k) mulNumWin dig))) (1 + 2 * w) bits
      = (mSel p g_p w3 S k *
          (∑ l ∈ Finset.range mulNumWin, dig l * (2 ^ wM) ^ l)) % p := by
  rw [measSelMulWired_value p wM w bits mulNumWin (window w3 S k)
        (mFamAt p g_p w3 k) dig hw hp hp2 hdig hlow]
  rw [mFamAt_eq_mSel]

/-- **HEADLINE (loop3 windowed value): the fold reaches `g_p^S mod p`, one step
    quantum-realized.**  Packaging P2 + P2b: the multiplicative loop3 exponent fold
    over all `M` width-`w3` windows of the reduced exponent `S`

      (i)  reaches `expProdFold ... M = g_p^S mod p` (the digit collapse, `hS`), AND
      (ii) its step `k` is EXECUTED by the MEASURED window-selected multiply on the
           object's OWN `EGate.applyNat`: when the multiplicand digits `dig` recompose
           the running product `runProd := expProdFold ... k` and the exponent value
           `window w3 S k` is wired into every window's high address bits, the quantum
           accumulator lands at `expProdFold ... (k+1)`.

    This is the loop3 windowed value core: the g_p^S mod p exponentiation, with the
    per-window multiply realized on the measured object (NOT a per-bit routed control).
    The single quantum OBJECT threading all `M` steps in place is the named follow-on
    (needs the measured swap-back / state restoration -- see file header). -/
theorem rowLoop3Windowed_value (p g_p wM w bits mulNumWin w3 S M k : Nat)
    (dig : Nat → Nat)
    (hw : 0 < w) (hp : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hS : S < (2 ^ w3) ^ M) (hkM : k < M)
    (hdig : ∀ l, dig l + 2 ^ wM * window w3 S k < 2 ^ w) (hlow : ∀ l, dig l < 2 ^ wM)
    -- the multiplicand digits recompose the running product after `k` fold steps
    (hrun : (∑ l ∈ Finset.range mulNumWin, dig l * (2 ^ wM) ^ l) = expProdFold p g_p w3 S k) :
    expProdFold p g_p w3 S M = g_p ^ S % p
    ∧ decodeAccOf cuccaroAdder
        (EGate.applyNat (measSelMul p wM w bits mulNumWin (mFamAt p g_p w3 k))
          (mulInputOf cuccaroAdder w bits mulNumWin
            (concatExpWord w wM (window w3 S k) mulNumWin dig))) (1 + 2 * w) bits
      = expProdFold p g_p w3 S (k + 1) := by
  refine ⟨expProdFold_collapse p g_p w3 S M hp hS, ?_⟩
  rw [rowLoop3WindowedStep_value p g_p wM w bits mulNumWin w3 S k dig
        hw (by omega) hp2 hdig hlow, hrun]
  -- (mSel k * runProd) % p = expProdFold (k+1)   by definition of the fold step.
  rw [expProdFold]

/-============================================================================
  PART 3 -- THE COUNT (HONEST -- on the windowed object's OWN `EGate.toffoli`).

  The value-faithful loop3 windowed step is the MEASURED window-selected multiply
  `measSelMul p wM w bits mulNumWin mFam = measWindowedModNMulT w bits p (Tsel...)`,
  whose per-window measured step has Toffoli `4*w*2^w + 8*bits`
  (`toffoli_measWindowedModNStepT`).  So over `mulNumWin` windows the step's OWN
  Toffoli is `mulNumWin * (4*w*2^w + 8*bits)`.

  HONEST FINDING (reported, NOT forced): this is the MEASURED windowed-multiply
  n-track cost.  It is DIFFERENT from the count-model's loop3 body per-window cost
  `lookupCost w3 + 2*addCostPlain ell = (2^w3 - 1) + 2*ell = 7 + 42 = 49`
  (`RealModexpConnected.tcount_rowLoop3BodyC` on `EGate.toffoli`), for two structural
  reasons:
    (1) the count-model row is a PLAIN lookup-add family `loop3BodyPlain` (one lookup
        + two plain adds), NOT a measured modular multiply;  and
    (2) the value-faithful step reads a WIDER concatenated address `w = wE + wM`
        (exponent tag in the high bits) whose lookup cost `2^w` dominates the narrow
        `2^w3` of the count-model.
  We report BOTH numbers below; we do NOT coerce the measured object's own count onto
  the count-model's `757400 * 49 + 21640 * 63`.
============================================================================-/

/-- **Toffoli count of the loop3 windowed step (the object's OWN count).**  The
    measured window-value-selected multiply over `mulNumWin` windows costs
    `mulNumWin * (4*w*2^w + 8*bits)` Toffoli -- the MEASURED n-track.  (Same fold
    shape as `toffoli_rowLoop2Measured`; each measured step is `4*w*2^w + 8*bits`
    via `toffoli_measWindowedModNStepT`, and the T-counts are multiples of 7 so no
    rounding is lost across the `EGate.toffoli` fold.) -/
theorem toffoli_measSelMul (p wM w bits mulNumWin : Nat) (mFam : Nat → Nat) :
    EGate.toffoli (measSelMul p wM w bits mulNumWin mFam)
      = mulNumWin * (4 * w * 2 ^ w + 8 * bits) := by
  unfold measSelMul
  -- Fold-of-constant Toffoli: mirror `toffoli_rowLoop2Measured`'s local reasoning.
  have htc : ∀ n, EGate.tcount
      ((List.range n).foldl (fun g j =>
          EGate.seq g (FormalRV.Audit.Gidney2025.RealModexpLoop2Measured.measWindowedModNStepT
            w bits p (Tsel p wM mFam) (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
            (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) j)) (EGate.base Gate.I))
        = n * (7 * (4 * w * 2 ^ w + 8 * bits)) := by
    intro n
    induction n with
    | zero => simp [EGate.tcount, Gate.tcount]
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        show EGate.tcount ((List.range m).foldl _ (EGate.base Gate.I))
            + EGate.tcount (FormalRV.Audit.Gidney2025.RealModexpLoop2Measured.measWindowedModNStepT
                w bits p (Tsel p wM mFam) _ _ _ m)
          = (m + 1) * (7 * (4 * w * 2 ^ w + 8 * bits))
        have hstep : EGate.tcount
            (FormalRV.Audit.Gidney2025.RealModexpLoop2Measured.measWindowedModNStepT
              w bits p (Tsel p wM mFam) (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
              (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) m)
            = 7 * (4 * w * 2 ^ w + 8 * bits) := by
          unfold FormalRV.Audit.Gidney2025.RealModexpLoop2Measured.measWindowedModNStepT
          simp only [EGate.tcount]
          rw [FormalRV.Shor.WindowedCircuit.tcount_copyWindow,
              FormalRV.Shor.MeasuredWindowedModN.tcount_measModNLookupAddStep]
          ring
        rw [ih, hstep]; ring
  unfold EGate.toffoli FormalRV.Audit.Gidney2025.RealModexpLoop2Measured.measWindowedModNMulT
  rw [htc mulNumWin,
      show mulNumWin * (7 * (4 * w * 2 ^ w + 8 * bits))
        = (mulNumWin * (4 * w * 2 ^ w + 8 * bits)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **The count-model's loop3 body per-window Toffoli** (for comparison): the plain
    lookup-add family `loop3BodyPlain` costs `lookupCost w3 + 2*addCostPlain ell`
    Toffoli per window.  At the RSA-2048 schedule `w3 = 3, ell = 21` this is
    `(2^3 - 1) + 2*21 = 7 + 42 = 49` -- and the whole count-model body row is
    `P_actual*(W3-2)*W3 = 21640*5*7 = 757400` windows, `757400 * 49 = 37112600`
    Toffoli; the startup row is `P_actual * lookupCost(2*w3) = 21640 * 63 = 1363320`.
    (These are the count-model numbers `RealModexpConnected.tcount_rowLoop3BodyC` /
    `tcount_rowLoop3StartupC` divided by 7.) -/
theorem countModel_loop3_body_perWindow :
    FormalRV.Audit.Gidney2025.ToffoliReproduction.lookupCost 3
        + 2 * FormalRV.Audit.Gidney2025.ToffoliReproduction.addCostPlain 21 = 49
    ∧ 21640 * 5 * 7 = 757400
    ∧ 757400 * 49 = 37112600
    ∧ 21640 * FormalRV.Audit.Gidney2025.ToffoliReproduction.lookupCost 6 = 1363320 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **HONEST GAP: the measured windowed step's OWN count vs the count-model's `49`.**
    At the count-model's mul schedule, the value-faithful MEASURED window-selected
    multiply's per-window Toffoli `4*w*2^w + 8*bits` does NOT equal the count-model's
    plain-lookup-add `49`.  Concretely with a WIDE concatenated address `w = 6`
    (`wE = 3` exponent + `wM = 3` mul) and `bits = 42` (`= 2*ell`):
    `4*6*2^6 + 8*42 = 1536 + 336 = 1872 != 49`.  The measured multiply n-track is
    strictly costlier than the count-model's integer-gadget lookup-add row; the gap
    is (1) measured-multiply vs plain-lookup-add and (2) the wider concatenated
    address.  We report this rather than force `49`. -/
theorem measured_step_count_neq_countModel :
    (4 * 6 * 2 ^ 6 + 8 * 42 : Nat) = 1872 ∧ (1872 : Nat) ≠ 49 := by
  refine ⟨by decide, by decide⟩

/-============================================================================
  PART 5 -- NON-VACUITY witness for the whole value core + count.

  Small prime `p = 5`, base `g_p = 2`, `w3 = 1`, reduced exponent `S = 3` (binary
  `11`: windows `v_0 = 1, v_1 = 1`, MIXED), `M = 2`.  The classical fold reaches
  `expProdFold = g_2^3 mod 5 = 8 mod 5 = 3` (mSel_0 = 2, mSel_1 = 4; fold 1 -> 2 -> 3).
  The count pins to a concrete number on `measSelMul`'s OWN Toffoli.
============================================================================-/

/-- **NON-VACUITY (value).**  The multiplicative loop3 fold at `p = 5, g_p = 2,
    w3 = 1, S = 3` over `M = 2` windows reaches `expProdFold = 3 = 2^3 mod 5`, the
    genuine modular exponentiation on a MIXED-window exponent (`S = 0b11`).  Both the
    concrete value (`decide`) and the collapse theorem agree. -/
theorem rowLoop3Windowed_value_witness :
    expProdFold 5 2 1 3 2 = 3
    ∧ expProdFold 5 2 1 3 2 = 2 ^ 3 % 5 := by
  refine ⟨by decide, ?_⟩
  rw [expProdFold_collapse 5 2 1 3 2 (by norm_num) (by decide)]

/-- **NON-VACUITY (count).**  The MEASURED loop3 windowed step's OWN Toffoli pins to
    a concrete number at `p = 5, wM = 1, w = 2, bits = 4, mulNumWin = 1`:
    `1 * (4*2*2^2 + 8*4) = 32 + 32 = 64` -- the measured n-track cost, decide-checked
    via the closed form `toffoli_measSelMul`. -/
theorem rowLoop3Windowed_count_witness :
    EGate.toffoli (measSelMul 5 1 2 4 1 (mFamAt 5 2 1 0)) = 64 := by
  rw [toffoli_measSelMul]; norm_num

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean digit_sum_lt
#verify_clean window_digit_sum
#verify_clean window_concatExpWord
#verify_clean concatExpWord_hsel
#verify_clean concatExpWord_lt
#verify_clean window_concatExpWord_low
#verify_clean measSelMulWired_value
#verify_clean expProdFold_lt
#verify_clean expProdFold_eq_prod
#verify_clean expProdFold_collapse
#verify_clean mFamAt_eq_mSel
#verify_clean rowLoop3WindowedStep_value
#verify_clean rowLoop3Windowed_value
#verify_clean toffoli_measSelMul
#verify_clean countModel_loop3_body_perWindow
#verify_clean measured_step_count_neq_countModel
#verify_clean rowLoop3Windowed_value_witness
#verify_clean rowLoop3Windowed_count_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed
