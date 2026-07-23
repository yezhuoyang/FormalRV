/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3InPlace
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917, technique B), loop3 -- the MEASURED, IN-PLACE
  windowed modular EXPONENTIATION `y <- g_pj^(reduced S) mod pj`.

  ## What this file delivers (the DELIVERABLES on top of the de-risk step)

  The step file `RealModexpLoop3InPlaceStep` closed the ONE-window in-place
  selected multiply `selMulInPlace` with FULL state restoration on the MEASURED
  object's own `EGate.applyNat` (`selMulInPlace_value`): a `ModNMulReady` state
  with y-value `y < p` maps to `ModNMulReady` with y-value `(mSel*y) % p`, the
  running product threaded IN PLACE by the acc<->y swap-back.

  Here we FOLD it over the exponent windows.  `rowLoop3InPlace` is the `M`-fold of
  `selMulInPlace` with the per-window multiplier `mSel_k = g_pj^(v_k*(2^w3)^k) mod pj`
  (`v_k = window w3 S k`) baked into the table, and inverse `mSelInv_k`.  Because
  every window restores `ModNMulReady`, the fold composes by induction and lands the
  y-register at `(Prod_{k<M} mSel_k) * y mod pj`.  Starting from `y = 1` this is
  `g_pj^S mod pj` exactly (the base-`2^w3` digit expansion of the reduced exponent
  `S`, via `expProdFold_collapse` / `WindowedArith.windowed_exp_modProduct`).

  ## `hrun` is DISCHARGED (not assumed)

  `RealModexpLoop3Windowed.rowLoop3Windowed_value` carries the hypothesis

      hrun : (Sum_l dig l * (2^wM)^l) = expProdFold p g_p w3 S k

  -- the multiplicand digits of step `k` must recompose the running product.  Here
  there is NO such hypothesis: the swap-back MECHANICALLY threads the running product
  through the y-register, and `rowLoop3InPlace_correct` proves the fold value BY
  INDUCTION over the windows (each step's multiplicand IS the previous step's clean
  output y-register, established by `selMulInPlace_value`'s state restoration).  So
  `rowLoop3InPlace_value` reaches `g_pj^S mod pj` UNCONDITIONALLY on `EHNoWrap`-style
  runtime assumptions -- the `hrun` invariant is a THEOREM of the swap-back.

  ## The COUNT (on the object's OWN `EGate.toffoli`, Gidney's actual 2*w3 lookup)

  Each window is `selMulInPlace` = two measured passes + a T-free swap, costing
  `2 * (mulNumWin * (4*w*2^w + 8*bits))` Toffoli (`toffoli_selMulInPlace`).  So the
  `M`-window exponentiation costs `M * 2 * (mulNumWin * (4*w*2^w + 8*bits))`.  At
  Gidney's ACTUAL loop3 lookup address width `w = 2*w3` (the concatenated
  `Q_l = (Q_l1 << window3b) | Q_l0`, detailed_example_code.py:191, is
  `2^(2*w3)`-addressed), the per-pass lookup term is `4*(2*w3)*2^(2*w3) + 8*bits` --
  Gidney's real `2^(2*w3)`-addressed unary-iteration cost, NOT the repo's earlier
  narrow `2^w3` reimplementation.  We report the honest closed form and instantiate
  it at `w = 2*w3` (`toffoli_rowLoop3InPlace_gidney2w3`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3InPlaceStep
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3Windowed

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3InPlace

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedArith
open FormalRV.Audit.Gidney2025.RealModexpLoop3InPlaceStep
open FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed

/-============================================================================
  PART 1 -- The per-window inverse multiplier and the invertibility contract.

  The forward multiplier is the paper's `mSel p g_p w3 S k = g_p^(v_k*(2^w3)^k) % p`
  (from `RealModexpLoop3Windowed`).  Its mod-`p` inverse (needed for the swap-back's
  clearing pass) is `g_pinv^(v_k*(2^w3)^k) % p`, and `mSel_k * mSelInv_k % p = 1`
  follows from the BASE inverse `g_p * g_pinv % p = 1` by `mul_pow_mod_one`.
============================================================================-/

/-- **The per-exponent-window inverse multiplier.**  Mirrors `mSel` but with the
    inverse base `g_pinv`: `mSelInv g_pinv w3 S k = g_pinv^(v_k*(2^w3)^k) mod p`,
    where `v_k = window w3 S k`.  It is the mod-`p` inverse of `mSel k`. -/
def mSelInv (p g_pinv w3 S k : Nat) : Nat :=
  g_pinv ^ (window w3 S k * (2 ^ w3) ^ k) % p

/-- Each inverse multiplier is `< p`. -/
theorem mSelInv_lt (p g_pinv w3 S k : Nat) (hp : 0 < p) : mSelInv p g_pinv w3 S k < p :=
  Nat.mod_lt _ hp

/-- **The per-window invertibility contract.**  `mSel k * mSelInv k % p = 1` from the
    BASE inverse `g_p * g_pinv % p = 1` (lift to the window exponent by
    `ModExp.mul_pow_mod_one`). -/
theorem mSel_mSelInv_inv (p g_p g_pinv w3 S k : Nat) (hp1 : 1 < p)
    (hinv : g_p * g_pinv % p = 1) :
    mSel p g_p w3 S k * mSelInv p g_pinv w3 S k % p = 1 := by
  unfold mSel mSelInv
  exact FormalRV.BQAlgo.mul_pow_mod_one g_p g_pinv p (window w3 S k * (2 ^ w3) ^ k)
    hp1 hinv

/-============================================================================
  PART 2 -- The MEASURED IN-PLACE windowed exponentiation object.

  `rowLoop3InPlace` is the `M`-fold of the measured in-place selected multiply, the
  per-window multiplier being the paper's `mSel k` (baked into the `Tselc` table).
  Structurally the loop3 analogue of `windowedModNMulInPlaceSeq` on the MEASURED
  `EGate` track, with the multiplier chosen per exponent window.
============================================================================-/

/-- **The MEASURED loop3 in-place windowed exponentiation.**  The left-fold of the
    measured in-place selected multiply `selMulInPlace` over the `M` exponent windows,
    window `k` multiplying (in place) by `mSel k` with inverse `mSelInv k`.  A pure
    syntactic `EGate` circuit; every window restores `ModNMulReady`, so the fold
    threads the running product with NO growing scratch. -/
def rowLoop3InPlace (p g_p g_pinv w3 S w bits mulNumWin M : Nat) : EGate :=
  (List.range M).foldl
    (fun g k =>
      EGate.seq g (selMulInPlace p (mSel p g_p w3 S k) (mSelInv p g_pinv w3 S k)
        w bits mulNumWin))
    (EGate.base Gate.I)

/-============================================================================
  PART 3 -- THE FOLD VALUE + STATE RESTORATION (hrun DISCHARGED by the swap-back).

  By induction over the windows, `n` measured in-place multiplies land the y-register
  at `(Prod_{k<n} mSel k) * y mod p`, restoring `ModNMulReady` after EVERY window.
  This is where `hrun` is discharged: each step's multiplicand IS the previous step's
  clean output y-register (the swap-back restored it), NOT an assumed digit-recompose.
============================================================================-/

/-- **THE FOLD (hrun DISCHARGED).**  `n <= M` measured in-place selected multiplies by
    `mSel 0, ..., mSel (n-1)` land the y-register at `(Prod_{k<n} mSel k) * y mod p`,
    returning `ModNMulReady` (clean accumulator/addend/carry/flag) after EVERY window
    -- on the MEASURED object's OWN `EGate.applyNat`.  Proven by induction using
    `selMulInPlace_value`'s per-window state restoration; NO `hrun` hypothesis (the
    swap-back threads the running product mechanically). -/
theorem rowLoop3InPlace_correct (p g_p g_pinv w3 S w bits mulNumWin M y : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits) (hp1 : 1 < p)
    (hp2 : 2 * p ≤ 2 ^ bits) (hy : y < p)
    (hinv : g_p * g_pinv % p = 1)
    (f : Nat → Bool) (hf : ModNMulReady w bits mulNumWin y f) :
    ∀ n, n ≤ M →
      ModNMulReady w bits mulNumWin
        ((∏ k ∈ Finset.range n, mSel p g_p w3 S k) * y % p)
        (EGate.applyNat (rowLoop3InPlace p g_p g_pinv w3 S w bits mulNumWin n) f) := by
  have hp : 0 < p := by omega
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.prod_range_zero, Nat.one_mul, Nat.mod_eq_of_lt hy]
    show ModNMulReady w bits mulNumWin y (EGate.applyNat (EGate.base Gate.I) f)
    simp only [EGate.applyNat, Gate.applyNat_I]
    exact hf
  | succ n ih =>
    intro hn
    have hsplit : rowLoop3InPlace p g_p g_pinv w3 S w bits mulNumWin (n + 1)
        = EGate.seq (rowLoop3InPlace p g_p g_pinv w3 S w bits mulNumWin n)
            (selMulInPlace p (mSel p g_p w3 S n) (mSelInv p g_pinv w3 S n)
              w bits mulNumWin) := by
      unfold rowLoop3InPlace
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit]
    simp only [EGate.applyNat]
    -- After `n` windows: `ModNMulReady` with y-value the running product.
    have ihn := ih (by omega)
    have hyn : (∏ k ∈ Finset.range n, mSel p g_p w3 S k) * y % p < p := Nat.mod_lt _ hp
    -- Window n+1: one more in-place selected multiply, by `selMulInPlace_value`.
    have hstep := selMulInPlace_value p (mSel p g_p w3 S n) (mSelInv p g_pinv w3 S n)
      w bits mulNumWin ((∏ k ∈ Finset.range n, mSel p g_p w3 S k) * y % p)
      hw hbits hp hp2 hyn (mSelInv_lt p g_pinv w3 S n hp)
      (mSel_mSelInv_inv p g_p g_pinv w3 S n hp1 hinv) _ ihn
    -- Fold the new factor `mSel n` into the running product.
    have hval : mSel p g_p w3 S n *
          ((∏ k ∈ Finset.range n, mSel p g_p w3 S k) * y % p) % p
        = (∏ k ∈ Finset.range (n + 1), mSel p g_p w3 S k) * y % p := by
      rw [Finset.prod_range_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show mSel p g_p w3 S n * ((∏ k ∈ Finset.range n, mSel p g_p w3 S k) * y)
              = (∏ k ∈ Finset.range n, mSel p g_p w3 S k) * mSel p g_p w3 S n * y from by
            ring]
    rw [← hval]
    exact hstep

/-============================================================================
  PART 4 -- HEADLINE: the loop3 in-place exponentiation reaches `g_pj^S mod pj`.

  Starting from the clean encoded input with y-register `1` (the exponentiation
  identity), the full `M`-window fold lands the y-register at
  `(Prod_{k<M} mSel k) * 1 mod p = expProdFold ... M = g_pj^S mod pj` (the digit
  collapse of `RealModexpLoop3Windowed`).  This is the loop3 value core -- WITHOUT
  the `hrun` assumption.
============================================================================-/

/-- **HEADLINE (VALUE, hrun DISCHARGED).**  On the clean encoded input with y-register
    `1`, the MEASURED loop3 in-place windowed exponentiation lands the y-register at
    `g_pj^(reduced S) mod pj` -- the genuine modular exponentiation the paper computes
    per prime.  Requires only: window/size positivity, the modulus fit `2*pj <= 2^bits`,
    the base inverse `g_pj * g_pjinv % pj = 1`, and the reduced exponent fitting the
    `M` width-`w3` windows (`S < (2^w3)^M`).  NO `hrun` hypothesis -- the swap-back
    threads the running product (`rowLoop3InPlace_correct`), and the base-`2^w3` digit
    collapse (`expProdFold_collapse`) folds the product of per-window powers back to
    `g_pj^S`.  On the MEASURED object's OWN `EGate.applyNat`. -/
theorem rowLoop3InPlace_value (p g_p g_pinv w3 S w bits mulNumWin M : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits) (hp1 : 1 < p)
    (hp2 : 2 * p ≤ 2 ^ bits) (hinv : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ M) :
    decodeReg (fun i => 1 + 2 * w + (2 * bits + 1) + i) bits
        (EGate.applyNat (rowLoop3InPlace p g_p g_pinv w3 S w bits mulNumWin M)
          (mulInputOf cuccaroAdder w bits mulNumWin 1))
      = g_p ^ S % p := by
  have hp : 0 < p := by omega
  have hp_le : p ≤ 2 ^ bits := by omega
  -- Full-window fold from y = 1: y-register lands at (Prod_{k<M} mSel k) * 1 mod p.
  obtain ⟨hF, -, -, -, -⟩ := rowLoop3InPlace_correct p g_p g_pinv w3 S w bits mulNumWin M 1
    hw hbits hp1 hp2 hp1 hinv _ (modNMulReady_mulInputOf w bits mulNumWin 1) M (le_refl M)
  -- The running product `(Prod_{k<M} mSel k) * 1 mod p` collapses to `g_p^S mod p`.
  have hcollapse : (∏ k ∈ Finset.range M, mSel p g_p w3 S k) * 1 % p = g_p ^ S % p := by
    rw [Nat.mul_one, ← expProdFold_eq_prod p g_p w3 S hp1 M,
        expProdFold_collapse p g_p w3 S M hp1 hS]
  -- Read the y-register off the clean output block.
  have hbit : ∀ i, i < bits →
      EGate.applyNat (rowLoop3InPlace p g_p g_pinv w3 S w bits mulNumWin M)
          (mulInputOf cuccaroAdder w bits mulNumWin 1)
          (1 + 2 * w + (2 * bits + 1) + i)
        = (g_p ^ S % p).testBit i := by
    intro i hi
    rw [hF _ (by unfold inBlock; omega) (by omega)]
    rw [mulInputOf_eq_encodeReg cuccaroAdder w bits mulNumWin _ _
          (by unfold ulookup_ctrl_idx; omega)]
    rw [hcollapse]
    exact encodeReg_at _ _ _ i (by omega)
  rw [decodeReg_eq_mod_of_testBit _ bits (g_p ^ S % p) _ (fun i hi => hbit i hi)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hp_le)

/-- **HEADLINE (STATE, hrun DISCHARGED).**  The FULL restoration form: on the clean
    encoded input with y-register `1`, the loop3 in-place exponentiation lands the
    `ModNMulReady` state with y-value `g_pj^S mod pj` -- clean accumulator, addend,
    carry-in, comparison flag -- so it composes into the RNS product downstream. -/
theorem rowLoop3InPlace_readyState (p g_p g_pinv w3 S w bits mulNumWin M : Nat)
    (hw : 0 < w) (hbits : mulNumWin * w = bits) (hp1 : 1 < p)
    (hp2 : 2 * p ≤ 2 ^ bits) (hinv : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ M) :
    ModNMulReady w bits mulNumWin (g_p ^ S % p)
      (EGate.applyNat (rowLoop3InPlace p g_p g_pinv w3 S w bits mulNumWin M)
        (mulInputOf cuccaroAdder w bits mulNumWin 1)) := by
  have hp1' : 0 < p := by omega
  have hcollapse : (∏ k ∈ Finset.range M, mSel p g_p w3 S k) * 1 % p = g_p ^ S % p := by
    rw [Nat.mul_one, ← expProdFold_eq_prod p g_p w3 S hp1 M,
        expProdFold_collapse p g_p w3 S M hp1 hS]
  rw [← hcollapse]
  exact rowLoop3InPlace_correct p g_p g_pinv w3 S w bits mulNumWin M 1
    hw hbits hp1 hp2 hp1 hinv _ (modNMulReady_mulInputOf w bits mulNumWin 1) M (le_refl M)

/-============================================================================
  PART 5 -- THE COUNT (on the object's OWN `EGate.toffoli`, Gidney's 2*w3 lookup).

  Each window is `selMulInPlace` at `2 * (mulNumWin * (4*w*2^w + 8*bits))` Toffoli
  (`toffoli_selMulInPlace`).  Folding over `M` windows gives the closed form.  At
  Gidney's ACTUAL loop3 lookup address width `w = 2*w3` the per-pass lookup term is
  `4*(2*w3)*2^(2*w3)` -- his real `2^(2*w3)`-addressed cost.
============================================================================-/

/-- **HEADLINE (COUNT).**  The MEASURED loop3 in-place exponentiation costs exactly

      M * (2 * (mulNumWin * (4*w*2^w + 8*bits)))

    Toffoli -- `M` windows, each two measured passes plus a T-free swap.  On the
    object's OWN `EGate.toffoli`; `EGate.tcount` distributes over the fold and the
    per-window count is a multiple of 7 so no rounding is lost. -/
theorem toffoli_rowLoop3InPlace (p g_p g_pinv w3 S w bits mulNumWin M : Nat) :
    EGate.toffoli (rowLoop3InPlace p g_p g_pinv w3 S w bits mulNumWin M)
      = M * (2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits))) := by
  unfold rowLoop3InPlace EGate.toffoli
  -- Raw T-count of the fold: M * (7 * (2 * (mulNumWin*(...)))).
  have htc : ∀ n, EGate.tcount
      ((List.range n).foldl (fun g k =>
          EGate.seq g (selMulInPlace p (mSel p g_p w3 S k) (mSelInv p g_pinv w3 S k)
            w bits mulNumWin)) (EGate.base Gate.I))
        = n * (2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits)) * 7) := by
    intro n
    induction n with
    | zero => simp [EGate.tcount, Gate.tcount]
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        show EGate.tcount ((List.range m).foldl _ (EGate.base Gate.I))
            + EGate.tcount (selMulInPlace p (mSel p g_p w3 S m) (mSelInv p g_pinv w3 S m)
                w bits mulNumWin)
          = (m + 1) * (2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits)) * 7)
        -- Per-window T-count = toffoli * 7 (raw count is a multiple of 7).
        have hstep : EGate.tcount (selMulInPlace p (mSel p g_p w3 S m)
            (mSelInv p g_pinv w3 S m) w bits mulNumWin)
            = 2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits)) * 7 := by
          unfold selMulInPlace
          simp only [EGate.tcount]
          rw [FormalRV.Shor.WindowedCircuit.tcount_accYSwap cuccaroAdder w bits,
              tcount_measSelc, tcount_measSelc]
          ring
        rw [ih, hstep]; ring
  rw [htc M,
      show M * (2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits)) * 7)
        = (M * (2 * (mulNumWin * (4 * w * 2 ^ w + 8 * bits)))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-- **The Gidney 2*w3 lookup instantiation of the count.**  At Gidney's ACTUAL loop3
    lookup address width `w = 2*w3` (the concatenated `Q_l = (Q_l1 << window3b) | Q_l0`,
    detailed_example_code.py:191, is `2^(2*w3)`-addressed), the per-pass lookup term is
    `4*(2*w3)*2^(2*w3) + 8*bits` -- Gidney's real `2^(2*w3)`-addressed unary-iteration
    cost, NOT the repo's earlier narrow `2^w3`.  So the whole loop3 exponentiation is

      M * (2 * (mulNumWin * (4*(2*w3)*2^(2*w3) + 8*bits)))  Toffoli.

    Reported HONESTLY on the object's own `EGate.toffoli` (specialization of
    `toffoli_rowLoop3InPlace` at `w := 2*w3`). -/
theorem toffoli_rowLoop3InPlace_gidney2w3 (p g_p g_pinv w3 S bits mulNumWin M : Nat) :
    EGate.toffoli (rowLoop3InPlace p g_p g_pinv w3 S (2 * w3) bits mulNumWin M)
      = M * (2 * (mulNumWin * (4 * (2 * w3) * 2 ^ (2 * w3) + 8 * bits))) :=
  toffoli_rowLoop3InPlace p g_p g_pinv w3 S (2 * w3) bits mulNumWin M

/-============================================================================
  PART 6 -- NON-VACUITY witness (NON-DEGENERATE: a real prime, >= 2 exponent windows,
  a genuinely non-trivial power).

  Prime `p = 5`, base `g_p = 2` (a primitive root mod 5: ord_5(2) = 4), inverse
  `g_pinv = 3` (`2*3 = 6 = 1 mod 5`), window width `w3 = 1`, reduced exponent `S = 3`
  (binary `11`: TWO windows `v_0 = 1, v_1 = 1`, both non-zero -- genuinely multi-window),
  `M = 2`.  The loop3 in-place exponentiation reaches `2^3 mod 5 = 8 mod 5 = 3` -- a
  non-trivial power (neither 1 nor the identity, and both windows contribute).  Layout:
  `w = 4`, `bits = 4` (`= mulNumWin*w = 1*4`, so `2*p = 10 <= 16 = 2^bits`), `mulNumWin = 1`.
============================================================================-/

/-- **NON-VACUITY (VALUE).**  At the concrete non-degenerate instance `p = 5, g_p = 2,
    g_pinv = 3, w3 = 1, S = 3, w = 4, bits = 4, mulNumWin = 1, M = 2`, the measured
    loop3 in-place exponentiation lands the y-register at `2^3 mod 5 = 3` -- a genuine
    multi-window (`S = 0b11`, two non-zero windows) non-trivial modular power.  All
    hypotheses of `rowLoop3InPlace_value` are discharged concretely (`2*5 = 10 <= 16`). -/
theorem rowLoop3InPlace_value_witness :
    decodeReg (fun i => 1 + 2 * 4 + (2 * 4 + 1) + i) 4
        (EGate.applyNat (rowLoop3InPlace 5 2 3 1 3 4 4 1 2)
          (mulInputOf cuccaroAdder 4 4 1 1))
      = 3 := by
  rw [rowLoop3InPlace_value 5 2 3 1 3 4 4 1 2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by decide)]
  decide

/-- **NON-VACUITY (the value is genuinely non-trivial and multi-window).**  The witnessed
    power `2^3 mod 5 = 3` is neither `1` (not the identity) nor equal to the single-window
    partial `2^(v_0) mod 5 = 2` -- so BOTH exponent windows of `S = 0b11` contribute, and
    the exponentiation is a real, non-trivial multi-window power. -/
theorem rowLoop3InPlace_witness_nontrivial :
    (2 ^ 3 % 5 : Nat) = 3 ∧ (3 : Nat) ≠ 1 ∧ (3 : Nat) ≠ 2 ^ (window 1 3 0) % 5 := by
  refine ⟨by decide, by decide, ?_⟩
  show (3 : Nat) ≠ 2 ^ (window 1 3 0) % 5
  decide

/-- **NON-VACUITY (COUNT).**  The loop3 in-place exponentiation Toffoli count pins to a
    concrete number at `w = 4, bits = 4, mulNumWin = 1, M = 2`:
    `2 * (2 * (1 * (4*4*2^4 + 8*4))) = 2 * (2 * (256 + 32)) = 2 * 576 = 1152`, via the
    closed form. -/
theorem toffoli_rowLoop3InPlace_witness :
    EGate.toffoli (rowLoop3InPlace 5 2 3 1 3 4 4 1 2) = 1152 := by
  rw [toffoli_rowLoop3InPlace]; norm_num

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice,
    Quot.sound}.  Enforced (build-failing) via #verify_clean. -/

#verify_clean mSelInv_lt
#verify_clean mSel_mSelInv_inv
#verify_clean rowLoop3InPlace_correct
#verify_clean rowLoop3InPlace_value
#verify_clean rowLoop3InPlace_readyState
#verify_clean toffoli_rowLoop3InPlace
#verify_clean toffoli_rowLoop3InPlace_gidney2w3
#verify_clean rowLoop3InPlace_value_witness
#verify_clean rowLoop3InPlace_witness_nontrivial
#verify_clean toffoli_rowLoop3InPlace_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop3InPlace
