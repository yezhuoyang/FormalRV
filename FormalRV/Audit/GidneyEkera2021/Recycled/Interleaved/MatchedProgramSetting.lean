/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.MatchedProgramSetting
  ══════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE SETTING THAT MATCHES THE FROZEN PROGRAM'S EXPONENT STRUCTURE — and a correction to
  `SmallMatchedSetting`.**

  ## ⚠ THE CORRECTION FIRST

  `SmallMatchedSetting.smallS` (`ℓ = 1`, `m = 2`, `wEmax = 2`) satisfies the four AUDIT-side
  constraints, and that is all I checked when I built it.  It does **not** satisfy the PROGRAM's
  window model.

  `GE2021Paper.lean:1300-1301` guards `nExp = numMults · wExp` — the program tiles its exponent
  registers into windows of EXACTLY `wExp` bits, with no partial window — and the 2026-07-31
  cross-block read repair adds `nA % wExp = 0` (`:1259` commentary), where `nA = ℓ + m` is the first
  register's width.  At `smallS` that is `3 % 2 = 1 ≠ 0`.  §5 proves it.

  ⇒ The Audit side uses `numWindows L wE = L / wE + (if L % wE = 0 then 0 else 1)` — a PARTIAL last
  window is allowed.  The program's model has no partial window.  Matching therefore forces
  **`wEmax ∣ ℓ` and `wEmax ∣ (ℓ + m)`**, a constraint neither side states and which I missed.

  ## THE SETTING THAT DOES MATCH

  Re-running the search with exact tiling imposed gives `ℓ = 2`, `m = 2`, `wEmax = 2`, `wMmax = 3`,
  `cm = 17`, `rest = 0`, `nWin = 2` — and the exponent structure that falls out is

      nExp = 2ℓ + m = 6 ,   wExp = 2 ,   numMults = 3 ,   nA = ℓ + m = 4 ,   nB = ℓ = 2

  which are **exactly the frozen program's shipped values** (`fullEnvG`: `nExp = 6`, `numMults = 3`,
  `wExp = 2`, `nA = 4`; `Seam/SeamParameterMismatch` pins them).  Nothing about the program's exponent
  layout has to change.

  For the number theory, `EHNoWrap` at `ℓ = m = 2`, `d = 1` needs `r ≥ 2^4 + 2^2 = 20`.  Take
  `N = 55 = 5 · 11` — a genuine semiprime, unlike a prime power — with `g = 2`, whose order is
  `lcm(ord₅ 2, ord₁₁ 2) = lcm(4, 10) = 20`.  `EHNoWrap` is TIGHT.

  ⇒ **Only `bits` (6 → 63) and `N` (15 → 55) must change.**  That is a far smaller edit to the frozen
  environment than "re-instantiate at 414 bits", and it leaves the exponent column untouched.

  ⚠ SCOPE.  This is a SETTING plus the arithmetic that a matched environment must satisfy.  It does
  not build the environment, does not re-instantiate `ge2021FullShor`, and proves nothing about the
  program's LAYOUT constants (`regBase`/`accBase`/`addBase`/`recBase`/`ctrl`), which must be
  recomputed for 63-bit registers and are guarded separately at `GE2021Paper.lean:1307-1310`.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.SmallMatchedSetting
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (numWindows)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (eBase interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4 (kctrl)
open FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess (ehWindowError)
open FormalRV.Audit.GidneyEkera2021.DimensionMatchedWitness (kctrl_eq_widths)
open FormalRV.Audit.GidneyEkera2021.WindowErrorBound (ehWindowError_lt_eighth)
open FormalRV.Audit.GidneyEkera2021.SmallMatchedSetting (smallS)

set_option autoImplicit false

/-! ## §1. THE SETTING -/

/-- **`N = 55 = 5·11`, `g = 2` (order `20`), `ℓ = m = 2`, `bits = 63`.**

`ord₅ 2 = 4` and `ord₁₁ 2 = 10`, so `ord₅₅ 2 = lcm(4,10) = 20` — exactly the floor `EHNoWrap`
demands here. -/
def matchedS : EHWeldSetting where
  ℓ := 2
  m := 2
  d := 1
  g := 2
  y_elt := 2
  y_inv := 28
  N := 55
  bits := 63
  r := 20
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
    intro s hs0 hs20 hcon
    unfold Nat.ModEq at hcon
    interval_cases s <;> norm_num at hcon

/-! ## §2. `EHNoWrap`, TIGHT -/

/-- **★★★★★★ `EHNoWrap matchedS`** — `2^(2+2) + 2^2·1 = 20 ≤ 20 = r`. -/
theorem ehNoWrap_matchedS : EHNoWrap matchedS := by
  show (2 : Nat) ^ (2 + 2) + 2 ^ 2 * 1 ≤ 20
  norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.ehNoWrap_matchedS

/-- ⚠★★★★ **TIGHT** — `r = 19` would fail, so `g` must have order exactly `20`. -/
theorem ehNoWrap_matchedS_is_tight :
    (2 : Nat) ^ (matchedS.ℓ + matchedS.m) + 2 ^ matchedS.ℓ * matchedS.d = matchedS.r
    ∧ ¬ ((2 : Nat) ^ (matchedS.ℓ + matchedS.m) + 2 ^ matchedS.ℓ * matchedS.d ≤ 19) := by
  refine ⟨?_, ?_⟩
  · show (2 : Nat) ^ (2 + 2) + 2 ^ 2 * 1 = 20
    norm_num
  · show ¬ ((2 : Nat) ^ (2 + 2) + 2 ^ 2 * 1 ≤ 19)
    norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.ehNoWrap_matchedS_is_tight

/-! ## §3. THE FOUR AUDIT CONSTRAINTS AT `(wEmax, wMmax, cm, rest, nWin) = (2, 3, 17, 0, 2)` -/

/-- **`hbits`** — `eBaseDefaultVMul 2 3 17 = 63 = matchedS.bits`. -/
theorem matchedS_hbits :
    FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 2 3 (17 + 0)
      = matchedS.bits := by rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_hbits

/-- **The control width is `6`** — `(ℓ + m) + ℓ = 4 + 2`. -/
theorem matchedS_kctrl : kctrl matchedS 2 = 6 := by
  rw [kctrl_eq_widths matchedS 2 (by norm_num)]
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_kctrl

/-- **★★★★★ THE DIMENSION MATCHES** — `interleavedDimFF = 69 = 6 + 63`, since
    `(nWin + 1)·wEmax = 3·2 = 6 = kctrl`. -/
theorem matchedS_matched_dimension :
    interleavedDimFF 2 3 17 0 2 = kctrl matchedS 2 + eBase 2 3 17 0 := by
  rw [matchedS_kctrl]
  rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_matched_dimension

/-- **The windowing error clears `1/8`** — `W = 3`, `M = 6`, `2048·6·9 = 110592 < 2^17`. -/
theorem matchedS_windowError : ehWindowError matchedS 2 3 17 0 < 1 / 8 := by
  refine ehWindowError_lt_eighth matchedS 2 3 17 0 3 6 ?_ ?_ (by norm_num) (by norm_num)
  · show numWindows 2 2 + numWindows (2 + 2) 2 = 3
    norm_num [numWindows]
  · norm_num [FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.mulNumWin, numWindows]

#verify_clean FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_windowError

/-- **★★★★★★ ALL FOUR AUDIT CONSTRAINTS, JOINTLY.** -/
theorem matchedS_meets_four_constraints :
    EHNoWrap matchedS
    ∧ FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 2 3 (17 + 0) = matchedS.bits
    ∧ interleavedDimFF 2 3 17 0 2 = kctrl matchedS 2 + eBase 2 3 17 0
    ∧ 0 < (1 / 8 : ℝ) - ehWindowError matchedS 2 3 17 0 := by
  refine ⟨ehNoWrap_matchedS, matchedS_hbits, matchedS_matched_dimension, ?_⟩
  have := matchedS_windowError
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_meets_four_constraints

/-! ## §4. ★★★★★★ THE PROGRAM'S WINDOW MODEL IS SATISFIED — at its SHIPPED values -/

/-- **★★★★★★ THE EXPONENT STRUCTURE IS THE FROZEN PROGRAM'S, UNCHANGED.**

With `wExp = 2`:
* `nExp = 2ℓ + m = 6 = numMults · wExp = 3 · 2` — the program's exact-tiling guard
  (`GE2021Paper.lean:1300-1301`);
* `nA = ℓ + m = 4`, and `nA % wExp = 0` — the cross-block read repair's side condition;
* `nB = ℓ = 2 ≤ 4 = nA` — its companion.

All three are the values `fullEnvG` ships (`nExp = 6`, `numMults = 3`, `wExp = 2`, `nA = 4`).

⇒ **The exponent column of the frozen program needs no change at all.** -/
theorem matchedS_satisfies_the_program_window_model :
    (2 * matchedS.ℓ + matchedS.m = 3 * 2)
    ∧ ((matchedS.ℓ + matchedS.m) % 2 = 0)
    ∧ (matchedS.ℓ ≤ matchedS.ℓ + matchedS.m) := by
  refine ⟨?_, ?_, ?_⟩
  · show 2 * 2 + 2 = 3 * 2
    norm_num
  · show (2 + 2) % 2 = 0
    norm_num
  · show (2 : Nat) ≤ 2 + 2
    norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_satisfies_the_program_window_model

/-- **The exponent registers tile EXACTLY at `wEmax = 2`** — no partial window on either side, which
    is what reconciles the Audit `numWindows` model with the program's `nExp = numMults · wExp`. -/
theorem matchedS_tiles_exactly :
    matchedS.ℓ % 2 = 0 ∧ (matchedS.ℓ + matchedS.m) % 2 = 0 := by
  refine ⟨?_, ?_⟩
  · show (2 : Nat) % 2 = 0
    norm_num
  · show (2 + 2 : Nat) % 2 = 0
    norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_tiles_exactly

/-! ## §5. ⚠ THE CORRECTION TO `SmallMatchedSetting` -/

/-- ⚠★★★★★★ **`smallS` DOES NOT SATISFY THE PROGRAM'S WINDOW MODEL.**

At `smallS` (`ℓ = 1`, `m = 2`) with `wEmax = 2`, the first exponent register has width
`nA = ℓ + m = 3`, and `3 % 2 = 1 ≠ 0` — so the program's cross-block read side condition fails, and
its exponent registers do not tile into whole `wExp`-wide windows.

⇒ `SmallMatchedSetting` checked the four AUDIT constraints and no more; `smallS` is a valid EH
setting but is NOT a re-instantiation target for THIS program.  `matchedS` supersedes it.

⚠ Recorded as a theorem rather than a docstring edit, because the previous module's headline reads
as if `bits = 63, N = 11` were the target. -/
theorem smallS_fails_the_program_window_model :
    (smallS.ℓ + smallS.m) % 2 ≠ 0 := by
  show (1 + 2 : Nat) % 2 ≠ 0
  norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.smallS_fails_the_program_window_model

/-! ## §6. WHAT MUST CHANGE, AND WHAT MUST NOT -/

/-- **★★★★★ ONLY `bits` AND `N`.**

`matchedS.bits = 63` (the program ships `6`) and `matchedS.N = 55` (the program ships `15`), while
the exponent structure `nExp = 6`, `numMults = 3`, `wExp = 2`, `nA = 4` is already correct.

⇒ The frozen environment's edit is two values plus the derived `Ninv`, `w`/`numWin` (with
`bits = w · numWin`, and `63 = 7 · 9 = 9 · 7 = 21 · 3`), `cm = 17`, and the layout constants. -/
theorem only_bits_and_N_must_change :
    matchedS.bits = 63 ∧ matchedS.N = 55
    ∧ (63 = 7 * 9) ∧ (17 ≤ 63) := by
  refine ⟨rfl, rfl, by norm_num, by norm_num⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.only_bits_and_N_must_change

/-- ⚠★★★★ **AND `N = 55` IS A SEMIPRIME, NOT A PRIME POWER.**

`55 = 5 · 11`.  The smallest modulus admitting an element of order `≥ 20` is `25 = 5²`, which is a
prime power and therefore not an RSA-shaped instance; `55` is the smallest semiprime that does.

⚠ SCOPE: `EHWeldSetting` does not REQUIRE semiprimality — this records that the choice is
paper-shaped, not that the structure demands it. -/
theorem matchedS_modulus_is_a_semiprime :
    matchedS.N = 5 * 11 ∧ Nat.Prime 5 ∧ Nat.Prime 11 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  show (55 : Nat) = 5 * 11
  norm_num

#verify_clean
  FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting.matchedS_modulus_is_a_semiprime

end FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting
