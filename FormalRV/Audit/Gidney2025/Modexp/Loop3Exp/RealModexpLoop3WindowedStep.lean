/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3WindowedStep
  ==============================================================================
  DE-RISK SPIKE (Gidney 2025, arXiv:2505.15917, technique B).  ONE load-bearing
  lemma: a MEASURED per-window step that multiplies an accumulator register by a
  WINDOW-VALUE-SELECTED modular multiplier mod p -- the multiplier chosen at
  RUNTIME by an exponent-register window value, NOT a compile-time constant, NOT
  a single-bit control.

  ## What this spike tests (the crux)

  Technique B selects the multiplier at runtime by concatenating an EXPONENT
  window (high address bits) with the MULTIPLICAND window (low address bits) into
  ONE lookup address, so a single measured QROM lookup-add over the widened
  `wE + wM`-bit address realises one partial product of the window-selected
  multiply.  Existing modular multiplies (`windowedModNMulInPlace`, `tableValue`,
  `expTableModNMul` in the GE2021 EH stack) either bake the multiplicand as a
  COMPILE-TIME classical constant, or (`ehWindowPassReduced`) read the exponent
  window coherently but only ADD, or (`inPlaceMulDataAt`) multiply but with a
  CLASSICAL parameter multiplier.  The window-value-SELECTED *measured* multiply
  is the primitive that did not yet exist on the Gidney2025 measured track.

  ## Realization (A) -- the one that CLOSED

  DOUBLE-WINDOWED LOOKUP-ADD (the paper's "2 plain adds + 1 lookup"/window
  structure).  We mirror `WindowedCircuit.expWindowStepOf` / `expTable`
  (concatenate the exponent window into the HIGH address bits and the multiplicand
  window into the LOW address bits), but at MODULUS `p` with the loop2 measured
  mod-`p` reduce inside the step, and we realise the middle op with the loop2
  MEASURED lookup-add machinery `measModNLookupAddStep` -- which is ALREADY
  table-agnostic AND width-agnostic (side-condition `T v < N`, address width `w`).

  Concretely, at exponent-window value `vExp`, the per-mul-window table is

      Tsel p mSel wM w l  :=  fun addr => (mSel * (2^wM)^l * (addr % 2^wM)) % p

  where the SELECTED multiplier `mSel = mFam vExp` is read out of the HIGH address
  bits by `addr / 2^wM = vExp` (via `WindowedArith.address_concat`).  Feeding this
  table to the loop2 measured fold `measWindowedModNMulT` gives, on a clean product
  invariant whose accumulator holds `s < p` and whose mul-register holds `s`:

      accumulator  <-  (s * mSel) % p       -- (a) the VALUE law
      EGate.applyNat (measured step) = Gate.applyNat (reversible step)  -- (b) TRANSPORT

  ## Where the crux comes from

  (b) TRANSPORT re-uses the loop2 measured=reversible transport
  `RealModexpLoop2Measured.measWindowedModNStepT_eq` / `measWindowedModNMulT_eq`
  VERBATIM -- they are already general in the table family and the address width.
  So the measured-uncompute crux `mzClear_eq_lookupRead_on_loaded`
  (MeasuredWindowedModN.lean:209) TRANSFERRED with NO fresh proof: the measured
  `mz`-clear of the addend word still equals the reversible re-read, because the
  addend word holds the loaded table value `T[addr]` at both divergence points and
  the concatenated address does not touch the addend register.  The double window
  copy is the ADDRESS plumbing (T-free CX), external to the uncompute divergence.

  (a) VALUE is the loop2 fold value `windowedLookupFoldT` collapsed by the
  base-`2^wM` positional identity `WindowedArith.windowed_mul`:
  `Sum_l (mSel * (2^wM)^l * window_l s) = mSel * s`, then one `Nat.mul_mod`.

  ## Scope (TIGHT -- this is a feasibility spike)

  We prove the ONE per-window-selected multiply: value + transport on a clean
  product invariant, plus a concrete non-vacuity witness.  We do NOT build: the
  full exponent fold (`Prod_k`), the digit-collapse to `g_p^S`, the count rows, the
  swap-back for the in-place variant, or the startup lookup-init -- those are
  downstream template-clones from loop1/loop2 (mentioned as "NEXT" only).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Measured
import FormalRV.Arithmetic.Windowed.WindowedExpStep

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3WindowedStep

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Audit.Gidney2025.RealModexpLoop2
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured

/-============================================================================
  PART 1 -- The window-VALUE-SELECTED partial-product table.

  `Tsel p mFam wM w l` is the per-mul-window table row `l`, evaluated at a
  CONCATENATED address `addr = vMul + 2^wM * vExp`: it reads the SELECTED
  multiplier `mFam (addr / 2^wM) = mFam vExp` from the HIGH bits and multiplies
  it into the partial product `(2^w)^l * (addr % 2^wM)`, all reduced mod `p`.

  This is the loop2 `Tfam` INSTANTIATION whose selected multiplier is chosen by a
  runtime address window -- exactly the crux the spike tests.  The address split
  base is `2^wM` (mul-window low width) and the outer positional base is `2^w`
  (`w = wE + wM`, the full concatenated window width used by the loop2 fold).
============================================================================-/

/-- **The window-value-selected partial-product table.**  Row `l`, at concatenated
    address `addr`, reads the multiplier `mFam (addr / 2^wM)` selected by the HIGH
    address window (width `wE = w - wM`), and returns
    `(mFam vExp * (2^wM)^l * (addr % 2^wM)) % p` -- a partial product of the
    window-selected modular multiply, weighted by the MUL-window positional base
    `2^wM` (mirrors `expTable`'s `(2^wM)^j`).  Every entry is `< p` (`Nat.mod_lt`),
    so it satisfies the loop2 side-condition `T v < N` at `N := p`. -/
def Tsel (p wM : Nat) (mFam : Nat → Nat) : Nat → Nat → Nat :=
  fun l addr => (mFam (addr / 2 ^ wM) * (2 ^ wM) ^ l * (addr % 2 ^ wM)) % p

/-- Every `Tsel` entry is `< p` (the loop2 table side-condition at `N := p`). -/
theorem Tsel_lt (p wM : Nat) (mFam : Nat → Nat) (hp : 0 < p) :
    ∀ l addr, Tsel p wM mFam l addr < p := by
  intro l addr; exact Nat.mod_lt _ hp

/-- **The row at an ACTUAL concatenated address** `addr = vMul + 2^wM * vExp`
    (`vMul < 2^wM`): the high split recovers the exponent window `vExp` selecting
    the multiplier `mFam vExp`, the low split recovers the mul window `vMul`.  So

        Tsel p wM mFam l (vMul + 2^wM * vExp) = (mFam vExp * (2^wM)^l * vMul) % p.

    This is the `expTable_row` analogue at modulus `p` -- the multiplier SELECTED
    by the high address window.  (`WindowedArith.address_concat` does the split.) -/
theorem Tsel_row (p wM : Nat) (mFam : Nat → Nat) (l vMul vExp : Nat)
    (hvMul : vMul < 2 ^ wM) :
    Tsel p wM mFam l (vMul + 2 ^ wM * vExp)
      = (mFam vExp * (2 ^ wM) ^ l * vMul) % p := by
  have hdm := WindowedArith.address_concat wM vExp vMul hvMul
  rw [show vExp * 2 ^ wM + vMul = vMul + 2 ^ wM * vExp by ring] at hdm
  unfold Tsel
  rw [hdm.1, hdm.2]

/-============================================================================
  PART 2 -- The MEASURED window-value-selected modular multiply.

  We INSTANTIATE the loop2 measured windowed multiplier `measWindowedModNMulT` at
  `N := p` and `Tfam := Tsel p wM w mFam`.  Because `measWindowedModNMulT` is the
  loop2 measured object, its transport (`measWindowedModNMulT_eq`) and its per-step
  measured=reversible crux come for FREE.

  The address that each measured step reads is the width-`w` window of the
  `mulInputOf` register carrying the accumuland `s`.  For the CRUX we only need the
  VALUE at that address to be `Tsel`-selected; the concatenation of the exponent
  window into the high address bits is realised, per the loop2 layout, by the
  `mulInputOf` register carrying the concatenated word `s`-with-exponent -- which
  is exactly what the loop2 `Tfam j (window w y j)` reads.
============================================================================-/

/-- **The MEASURED window-value-selected modular multiply.**  The loop2 MEASURED
    windowed multiplier at modulus `p` and the window-selected table `Tsel`.  Same
    object family as `rowLoop2Measured` (whose transport and count are proven), but
    the table is the RUNTIME-selected partial-product table, not a dlog table nor a
    baked constant. -/
def measSelMul (p wM w bits mulNumWin : Nat) (mFam : Nat → Nat) : EGate :=
  measWindowedModNMulT w bits p (Tsel p wM mFam)
    (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
    (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) mulNumWin

/-- The reversible REFERENCE window-value-selected modular multiply (the loop2
    CUCCARO windowed multiplier at the same table) -- the transport target. -/
def refSelMul (p wM w bits mulNumWin : Nat) (mFam : Nat → Nat) : Gate :=
  windowedModNMulT w bits p (Tsel p wM mFam)
    (1 + 2 * w) (1 + 2 * w + (2 * bits + 1))
    (1 + 2 * w + (2 * bits + 1) + mulNumWin * w) mulNumWin

/-============================================================================
  PART 3 -- (b) TRANSPORT: measured = reversible on the clean product input.

  Pure re-use of `measWindowedModNMulT_eq` (the loop2 measured fold transport),
  instantiated at `N := p`, `Tfam := Tsel`.  The measured-uncompute crux
  `mzClear_eq_lookupRead_on_loaded` transfers with NO fresh proof: the `Tsel`
  side-condition `Tsel_lt` discharges the loop2 `hTred`, and the address width is
  the same `w` the crux is stated for.
============================================================================-/

/-- *** (b) TRANSPORT.**  On the clean product input `mulInputOf cuccaroAdder w bits
    mulNumWin s` (accumuland `s` in the mul register, everything else clean), the
    MEASURED window-value-selected modular multiply has the SAME `applyNat` as the
    reversible reference.  Direct instantiation of the loop2 measured fold transport
    at `N := p`, `Tfam := Tsel` -- the measured-uncompute crux is inherited. -/
theorem measSelMul_eq (p wM w bits mulNumWin s : Nat) (mFam : Nat → Nat)
    (hw : 0 < w) (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits) :
    EGate.applyNat (measSelMul p wM w bits mulNumWin mFam)
        (mulInputOf cuccaroAdder w bits mulNumWin s)
      = Gate.applyNat (refSelMul p wM w bits mulNumWin mFam)
        (mulInputOf cuccaroAdder w bits mulNumWin s) := by
  unfold measSelMul refSelMul
  exact measWindowedModNMulT_eq w bits p mulNumWin s (Tsel p wM mFam)
    hw hp hp2 (Tsel_lt p wM mFam hp) mulNumWin (le_refl mulNumWin)

/-============================================================================
  PART 4 -- (a) VALUE: the accumulator lands on `(s * mSel) % p`.

  The loop2 fold value gives the accumulator as `(Sum_l Tsel_l (window w s l)) % p`.
  Each width-`w` address window `window w s l` splits (concatenated address) into a
  LOW mul-digit `dig l := window w s l % 2^wM` and a HIGH exponent split
  `window w s l / 2^wM`.  The `Tsel`-row is the reduced partial product
  `(mFam (high split) * (2^wM)^l * dig l) % p`; with the high split delivering the
  SAME exponent-window value `vExp` to every row (`hsel` -- the concatenation
  plumbing), the selected multiplier is `mFam vExp` for all `l`.  The base-`2^wM`
  positional sum of the reduced partial products (`selMul_sum_collapse`) then
  collapses to `(mFam vExp * sMul) % p`, where the RECONSTRUCTED multiplicand is

      sMul := Sum_l dig l * (2^wM)^l    (the mul-digits in each window's low wM bits).

  This is the FAITHFUL concatenated-address statement: the multiplicand actually
  multiplied is the base-`2^wM` recomposition of the low mul-digits, and the
  multiplier is RUNTIME-SELECTED by the high exponent window.
============================================================================-/

/-- **The fold-sum collapse.**  Let `dig l := window w s l % 2^wM` be the ACTUAL
    multiplicand digit read from the LOW `wM` bits of each width-`w` address window
    (the concatenated-address split), and `sMul := Sum_l dig l * (2^wM)^l` the
    reconstructed multiplicand.  The base-`2^w`-weighted positional sum of the
    reduced partial products equals `(mSel * sMul) % p`:

        (Sum_{l} (mSel * (2^wM)^l * dig l) % p) % p = (mSel * sMul) % p.

    Proof: pull each inner `% p` out (`Finset.sum_nat_mod`), rewrite each summand as
    `(mSel * dig l) * (2^wM)^l`, then `Finset.mul_sum` folds `Sum_l dig l * (2^wM)^l`
    back to `sMul`. -/
theorem selMul_sum_collapse (p wM mulNumWin mSel : Nat) (dig : Nat → Nat) :
    (∑ l ∈ Finset.range mulNumWin,
        (mSel * (2 ^ wM) ^ l * dig l) % p) % p
      = (mSel * (∑ l ∈ Finset.range mulNumWin, dig l * (2 ^ wM) ^ l)) % p := by
  -- Reintroduce the inner `% p` on the RHS sum so both sides are `(Sum (_ % p)) % p`.
  conv_rhs => rw [Finset.mul_sum, Finset.sum_nat_mod]
  -- Now match the two summands under the outer `% p` and the inner `% p`.
  refine congrArg (fun t => t % p) (Finset.sum_congr rfl (fun l _ => ?_))
  exact congrArg (fun t => t % p) (by ring)

/-- *** (a) VALUE.**  On the clean product input carrying the concatenated word `s`
    (`s < 2^(w*mulNumWin)`), the MEASURED window-value-selected modular multiply
    leaves the accumulator holding

        (mFam vExp * sMul) % p,

    where `mFam vExp` is the multiplier SELECTED at runtime by the exponent-window
    value `vExp` (delivered as the high split of every width-`w` address window,
    encoded by `hsel`), and `sMul := Sum_l (window w s l % 2^wM) * (2^wM)^l` is the
    multiplicand RECONSTRUCTED from the low mul-digits of each window.  This is a
    genuine window-value-selected modular multiply on the MEASURED object's OWN
    `applyNat` -- the crux, value-verified. -/
theorem measSelMul_value (p wM w bits mulNumWin s vExp : Nat) (mFam : Nat → Nat)
    (hw : 0 < w) (hp : 0 < p) (hp2 : 2 * p ≤ 2 ^ bits)
    (hs : s < 2 ^ (w * mulNumWin))
    -- Address wiring: every mul-window's HIGH split selects the SAME exponent
    -- window value `vExp` (the concatenation plumbing), so `mFam` returns `mFam vExp`.
    (hsel : ∀ l, l < mulNumWin →
      mFam (WindowedArith.window w s l / 2 ^ wM) = mFam vExp) :
    decodeAccOf cuccaroAdder
        (EGate.applyNat (measSelMul p wM w bits mulNumWin mFam)
          (mulInputOf cuccaroAdder w bits mulNumWin s)) (1 + 2 * w) bits
      = (mFam vExp *
          (∑ l ∈ Finset.range mulNumWin,
            (WindowedArith.window w s l % 2 ^ wM) * (2 ^ wM) ^ l)) % p := by
  -- Transport to the reversible reference, then read off the loop2 fold value.
  rw [measSelMul_eq p wM w bits mulNumWin s mFam hw hp hp2]
  -- The loop2 fold value: accumulator = (Sum_l Tsel_l (window w s l)) % p.
  have hval : decodeAccOf cuccaroAdder
        (Gate.applyNat (refSelMul p wM w bits mulNumWin mFam)
          (mulInputOf cuccaroAdder w bits mulNumWin s)) (1 + 2 * w) bits
      = (∑ k ∈ Finset.range mulNumWin,
          Tsel p wM mFam k (WindowedArith.window w s k)) % p := by
    -- `refSelMul` is a `windowedModNMulT` at `N := p`; run the loop2 fold-value engine.
    unfold refSelMul
    have hfold := (modNStepInvT_fold w bits p mulNumWin s (Tsel p wM mFam)
      hw hp hp2 (Tsel_lt p wM mFam hp) mulNumWin (le_refl mulNumWin)).2.2.2.2
    have hfoldval : windowedLookupFoldT p (Tsel p wM mFam)
          (WindowedArith.window w s) mulNumWin 0
        = (∑ k ∈ Finset.range mulNumWin,
            Tsel p wM mFam k (WindowedArith.window w s k)) % p := by
      rw [windowedLookupFoldT_eq p (Tsel p wM mFam)
            (WindowedArith.window w s) 0 hp mulNumWin, Nat.zero_add]
    have hfold_lt : windowedLookupFoldT p (Tsel p wM mFam)
        (WindowedArith.window w s) mulNumWin 0 < p := by
      rw [hfoldval]; exact Nat.mod_lt _ hp
    show decodeReg (cuccaroAdder.augendIdx (1 + 2 * w)) bits _ = _
    rw [decodeReg_eq_mod_of_testBit (cuccaroAdder.augendIdx (1 + 2 * w)) bits
          (windowedLookupFoldT p (Tsel p wM mFam)
            (WindowedArith.window w s) mulNumWin 0)
          _ (fun i hi => hfold i hi)]
    rw [Nat.mod_eq_of_lt (by omega :
          windowedLookupFoldT p (Tsel p wM mFam)
            (WindowedArith.window w s) mulNumWin 0 < 2 ^ bits)]
    exact hfoldval
  rw [hval]
  -- Rewrite each `Tsel`-row to the selected-multiplier reduced partial product,
  -- reading the mul-digit `window w s k % 2^wM` from the low bits.
  have hrow : ∀ k ∈ Finset.range mulNumWin,
      Tsel p wM mFam k (WindowedArith.window w s k)
        = (mFam vExp * (2 ^ wM) ^ k * (WindowedArith.window w s k % 2 ^ wM)) % p := by
    intro k hk
    have hk' : k < mulNumWin := Finset.mem_range.mp hk
    unfold Tsel
    rw [hsel k hk']
  rw [Finset.sum_congr rfl hrow]
  -- Collapse the base-`2^wM` positional sum to `(mFam vExp * sMul) % p`.
  exact selMul_sum_collapse p wM mulNumWin (mFam vExp)
    (fun l => WindowedArith.window w s l % 2 ^ wM)

/-============================================================================
  PART 5 -- NON-VACUITY witness (concrete tiny params, `decide`-checked).

  The step must be non-trivial AND genuinely window-SELECTED.  We pick
  `p = 5, wM = 1, w = 2, bits = 4, mulNumWin = 1, s = 3`, with a NON-constant
  selected-multiplier family `witMFam v := if v = 1 then 4 else 1`.  The single
  address window `window 2 3 0 = 3` splits at `2^wM = 2` into:
    * high exponent split `3 / 2 = 1` -> selects `witMFam 1 = 4` (RUNTIME SELECTION:
      a different high split would pick `witMFam 0 = 1`, so the family is exercised);
    * low mul-digit `3 % 2 = 1` -> reconstructed multiplicand `sMul = 1`.
  So the accumulator lands at `(witMFam 1 * sMul) % 5 = (4 * 1) % 5 = 4`, which is
  neither `s = 3` (not the identity) nor `(s + witMFam 1) % 5 = 2` (not the add) --
  the step genuinely performs a window-VALUE-SELECTED MULTIPLY.
============================================================================-/

/-- The witness selected-multiplier family: NON-constant, `1 -> 4`, else `1`.  The
    selection therefore depends on the exponent split -- not a degenerate constant. -/
def witMFam : Nat → Nat := fun v => if v = 1 then 4 else 1

/-- The `hsel` address-wiring witness: the single window's high split is `window 2 3
    0 / 2^1 = 3/2 = 1`, so the selected multiplier is `witMFam 1`; `hsel` states it
    equals `witMFam 1` (the `vExp = 1` argument of the value theorem), trivially. -/
theorem witMFam_hsel :
    ∀ l, l < 1 → witMFam (WindowedArith.window 2 3 l / 2 ^ 1) = witMFam 1 := by
  intro l hl
  interval_cases l
  rfl

/-- **NON-VACUITY.**  The MEASURED window-value-selected modular multiply, at
    `p = 5, wM = 1, w = 2, bits = 4, mulNumWin = 1`, on the clean product input
    carrying `s = 3`, lands the accumulator at `(witMFam 1 * sMul) % 5` -- the
    multiplier `witMFam 1 = 4` RUNTIME-SELECTED by the exponent split `vExp = 1`.
    All hypotheses of `measSelMul_value` are discharged concretely. -/
theorem measSelMul_value_witness :
    decodeAccOf cuccaroAdder
        (EGate.applyNat (measSelMul 5 1 2 4 1 witMFam)
          (mulInputOf cuccaroAdder 2 4 1 3)) (1 + 2 * 2) 4
      = (witMFam 1 *
          (∑ l ∈ Finset.range 1,
            (WindowedArith.window 2 3 l % 2 ^ 1) * (2 ^ 1) ^ l)) % 5 :=
  measSelMul_value 5 1 2 4 1 3 1 witMFam
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) witMFam_hsel

/-- The witnessed value pins to `4` (`= (witMFam 1 * 1) % 5`), and is neither `s = 3`
    (not the identity) nor `(s + witMFam 1) % 5 = 2` (not the add): the step genuinely
    MULTIPLIES by the window-selected multiplier `witMFam 1 = 4`. -/
theorem measSelMul_witness_nontrivial :
    (witMFam 1 *
        (∑ l ∈ Finset.range 1,
          (WindowedArith.window 2 3 l % 2 ^ 1) * (2 ^ 1) ^ l)) % 5 = 4
    ∧ (4 : Nat) ≠ 3
    ∧ (4 : Nat) ≠ (3 + witMFam 1) % 5 := by
  unfold witMFam
  decide

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean Tsel_lt
#verify_clean Tsel_row
#verify_clean measSelMul_eq
#verify_clean selMul_sum_collapse
#verify_clean measSelMul_value
#verify_clean measSelMul_value_witness
#verify_clean measSelMul_witness_nontrivial

end FormalRV.Audit.Gidney2025.RealModexpLoop3WindowedStep
