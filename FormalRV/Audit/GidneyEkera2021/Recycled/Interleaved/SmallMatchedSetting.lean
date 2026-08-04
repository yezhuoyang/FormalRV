/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.SmallMatchedSetting
  ════════════════════════════════════════════════════════════════════════
  ★★★★★★ **A SECOND `EHWeldSetting`, AT `bits = 63` / `N = 11` — the target for re-instantiating
  the frozen program.**

  `Seam/SeamInstanceImpossibility` proves the frozen program (`bits = 6`) can never match any setting
  the capstone admits, because `hbits` forces `S.bits ≥ 9`.  The obvious question is then: how wide
  must the program actually be?  Until now the only answer available was `witnessS`'s **414**, which
  makes the instantiated AST enormous.

  It is much smaller than that, and the width floor `9` is NOT the binding constraint.

  ## What actually binds

  Four constraints must hold at ONE setting and ONE tuple:

  1. `hbits`  — `eBaseDefaultVMul wE wM (cm+rest) = S.bits`, i.e. `bits = 2 + 2(wE+wM) + 3(cm+rest)`;
  2. DIMENSION — `interleavedDimFF = kctrl + eBase`, i.e. `kctrl S wE = (nWin+1)·wE`;
  3. ERROR — `2048·M·W² < 2^cm` (`WindowErrorBound.ehWindowError_lt_eighth`);
  4. `EHNoWrap S` — `2^(ℓ+m) + 2^ℓ·d ≤ r`, forcing `r ≥ 10`.

  (3) is the binding one: it demands `cm ≥ 17`, and (1) then charges `3·17 = 51` bits for it.  So the
  program's width is driven by the coset register, not by the `≥ 9` floor.

  ## The tuple

  `ℓ = 1`, `m = 2`, `wEmax = 2`, `wMmax = 3`, `cm = 17`, `rest = 0`, `nWin = 1`, giving
  `bits = 63`, `kctrl = 4`, `W = 3`, `M = 6`, `interleavedDimFF = 67 = 4 + 63`,
  and `2048·6·9 = 110592 < 131072 = 2^17`.

  For the number theory take `N = 11`, `g = 2` (a primitive root, order `10`), `d = 1`:
  `EHNoWrap` reads `8 + 2 ≤ 10` — TIGHT.

  ⇒ **`bits = 63`, `N = 11`** replaces `bits = 414`, `N = 3599` as the re-instantiation target: a
  6.6× narrower register.

  ⚠ HONEST SCOPE.  `63` is the smallest value found by an exhaustive search over
  `ℓ ≤ 3, m ≤ 4, wEmax ≤ 19, wMmax ≤ 59, cm+rest ≤ 59` (`.recycle_design`-style numerics run before
  writing this).  It is a SEARCH minimum, not a proved one — no theorem here says `63` is optimal.
  What IS proved is that this tuple satisfies all four constraints.

  ⚠ And this does NOT re-instantiate the program.  It supplies the setting the program would have to
  match; building `ge2021FullShor` at `bits = 63` is a separate change to the object.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.DimensionMatchedWitness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (numWindows)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (eBase interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl)
open FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess (ehWindowError)
open FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness (kctrl_eq_widths)
open FormalRV.Audit.GidneyEkera2021.WindowErrorBound (ehWindowError_lt_eighth)

set_option autoImplicit false

/-! ## §1. THE SETTING -/

/-- **A small `EHWeldSetting`: `N = 11`, `g = 2` (order `10`), `bits = 63`.**

`g = 2` is a primitive root mod `11`, so `r = 10` — exactly the floor `EHNoWrap` demands at
`ℓ = 1`, `m = 2`, `d = 1`. -/
def smallS : EHWeldSetting where
  ℓ := 1
  m := 2
  d := 1
  g := 2
  y_elt := 2
  y_inv := 6
  N := 11
  bits := 63
  r := 10
  h_ℓ := by norm_num
  h_m := by norm_num
  h_d0 := by norm_num
  h_dlt := by norm_num
  h_y_elt := by norm_num
  h_y_inv := by unfold Nat.ModEq; norm_num
  h_N := by norm_num
  h_bits := by norm_num
  h_r_pos := by norm_num
  h_r_period := by unfold Nat.ModEq; norm_num
  h_r_minimal := by
    intro s hs0 hs10 hcon
    unfold Nat.ModEq at hcon
    interval_cases s <;> norm_num at hcon

/-! ## §2. ★★★★★ `EHNoWrap`, AND IT IS TIGHT -/

/-- **★★★★★★ `EHNoWrap smallS`** — `2^(1+2) + 2^1·1 = 10 ≤ 10 = r`.

⇒ A SECOND setting with the analytic premise proved, at a register 6.6× narrower than `witnessS`. -/
theorem ehNoWrap_smallS : EHNoWrap smallS := by
  show (2 : Nat) ^ (1 + 2) + 2 ^ 1 * 1 ≤ 10
  norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.ehNoWrap_smallS

/-- ⚠★★★★ **AND IT IS TIGHT — one less unit of order and it fails.**

`EHNoWrap` at `smallS` is an equality, so `r = 10` is exactly the minimum: the same setting with
`r = 9` would not satisfy it.  ⇒ `g` must be a primitive root mod `11`; no smaller order works. -/
theorem ehNoWrap_smallS_is_tight :
    (2 : Nat) ^ (smallS.ℓ + smallS.m) + 2 ^ smallS.ℓ * smallS.d = smallS.r
    ∧ ¬ ((2 : Nat) ^ (smallS.ℓ + smallS.m) + 2 ^ smallS.ℓ * smallS.d ≤ 9) := by
  refine ⟨?_, ?_⟩
  · show (2 : Nat) ^ (1 + 2) + 2 ^ 1 * 1 = 10
    norm_num
  · show ¬ ((2 : Nat) ^ (1 + 2) + 2 ^ 1 * 1 ≤ 9)
    norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.ehNoWrap_smallS_is_tight

/-! ## §3. THE MATCHED TUPLE `(wEmax, wMmax, cm, rest, nWin) = (2, 3, 17, 0, 1)` -/

/-- **`hbits`** — `eBaseDefaultVMul 2 3 17 = 63 = smallS.bits`. -/
theorem smallS_hbits :
    FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 2 3 (17 + 0) = smallS.bits := by
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.smallS_hbits

/-- **The control width is `4`** — `(ℓ + m) + ℓ = 3 + 1`, independent of `wEmax`. -/
theorem smallS_kctrl : kctrl smallS 2 = 4 := by
  rw [kctrl_eq_widths smallS 2 (by norm_num)]
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.smallS_kctrl

/-- **★★★★★ THE DIMENSION MATCHES** — `interleavedDimFF = 67 = 4 + 63 = kctrl + eBase`,
    because `(nWin + 1)·wEmax = 2·2 = 4 = kctrl`. -/
theorem smallS_matched_dimension :
    interleavedDimFF 2 3 17 0 1 = kctrl smallS 2 + eBase 2 3 17 0 := by
  rw [smallS_kctrl]
  rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.smallS_matched_dimension

/-- **The windowing error clears `1/8`** — `W = 3`, `M = 6`, and `2048·6·9 = 110592 < 2^17`. -/
theorem smallS_windowError : ehWindowError smallS 2 3 17 0 < 1 / 8 := by
  refine ehWindowError_lt_eighth smallS 2 3 17 0 3 6 ?_ ?_ (by norm_num) (by norm_num)
  · show numWindows 1 2 + numWindows (1 + 2) 2 = 3
    norm_num [numWindows]
  · norm_num [FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.mulNumWin, numWindows]

#verify_clean FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.smallS_windowError

/-! ## §4. ★★★★★★ ALL FOUR CONSTRAINTS, JOINTLY -/

/-- **★★★★★★ THE COMPLETE MATCHED INSTANCE.**

`EHNoWrap`, `hbits`, the dimension match, and a strictly positive `1/8 − ehWindowError` floor — at
ONE setting and ONE parameter tuple, with `bits = 63`.

⇒ This is the object the frozen program must be re-instantiated against.  Compare
`DimensionMatchedWitness.matched_tuple_meets_four_premises`, which achieves the same at
`witnessS`'s `bits = 414`. -/
theorem smallS_meets_four_constraints :
    EHNoWrap smallS
    ∧ FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 2 3 (17 + 0) = smallS.bits
    ∧ interleavedDimFF 2 3 17 0 1 = kctrl smallS 2 + eBase 2 3 17 0
    ∧ 0 < (1 / 8 : ℝ) - ehWindowError smallS 2 3 17 0 := by
  refine ⟨ehNoWrap_smallS, smallS_hbits, smallS_matched_dimension, ?_⟩
  have := smallS_windowError
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.smallS_meets_four_constraints

/-! ## §5. THE RE-INSTANTIATION TARGET -/

/-- **★★★★★ `bits = 63` CLEARS THE FLOOR AND IS FAR BELOW `witnessS`.**

`SeamInstanceImpossibility` proved the frozen program's `bits = 6` is below the forced floor `9`.
`smallS.bits = 63` clears it, and is `6.6×` narrower than the only previously available setting.

⇒ The actionable target: re-instantiate `ge2021FullShor` at `bits = 63`, `N = 11`. -/
theorem smallS_is_the_smaller_target :
    9 ≤ smallS.bits
    ∧ smallS.bits < FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.witnessS.bits := by
  constructor
  · show (9 : Nat) ≤ 63
    norm_num
  · show (63 : Nat) < 414
    norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.smallS_is_the_smaller_target

/-! ## §6. ⚠ CONTROLS -/

/-- ⚠★★★★★ **THE COSET REGISTER IS WHAT COSTS THE WIDTH, NOT THE `≥ 9` FLOOR.**

The error bound forces `2^cm > 2048·M·W² = 110592`, hence `cm ≥ 17`; `hbits` then charges `3·cm = 51`
of the `63` bits.  So shrinking the program further requires a better error bound, not a cleverer
choice of `ℓ`, `m` or the window widths.

Stated so `bits = 63` is not read as "close to the floor `9`". -/
theorem the_coset_register_dominates_the_width :
    110592 < 2 ^ 17 ∧ ¬ (110592 < 2 ^ 16) ∧ 3 * 17 = 51 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.the_coset_register_dominates_the_width

/-- ⚠★★★★ **THIS IS NOT A RE-INSTANTIATION OF THE PROGRAM.**

`smallS` is a SETTING.  Nothing here builds `ge2021FullShor` at `bits = 63`, and the shipped
program's width — `6`, proved by
`Seam/SeamParameterMismatch.ge2021_program_instance` — still does not match it.

⚠ Stated against `smallS.bits` alone rather than by importing the seam module: an `Audit/` module
should not depend on `Shor/ProgramAdapters/`, and the cross-tree fact belongs on that side. -/
theorem smallS_does_not_match_a_six_bit_program : smallS.bits ≠ 6 := by
  show (63 : Nat) ≠ 6
  norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting.smallS_does_not_match_a_six_bit_program

end FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting
