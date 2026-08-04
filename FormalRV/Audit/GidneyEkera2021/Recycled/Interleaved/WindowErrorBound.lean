/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowErrorBound
  ═════════════════════════════════════════════════════════════════════
  ★★★★★ **`ehWindowError < 1/8` — the bound that makes every Route-B floor NON-VACUOUS.**

  ## The defect: the whole column concluded `1/8 − ε` and never bounded `ε`

  Four headline theorems conclude `1/8 − ehWindowError … ≤ (some Born mass)`:

  * `RecycledDirectSuccess.interleavedRecycled_success_fromZero_direct`
  * `RecycledFibrePhysicsOnly.interleavedRecycled_success_fromZero_physics_only`
  * `Seam/RouteBCapstone.ge2021_program_record_band_success`
  * `Seam/FrozenChannelSeam.ge2021_frozen_program_record_band_success`

  Measured, not assumed: repo-wide, **exactly one** theorem mentioned `ehWindowError` before this
  module — `RecycledFibrePhysicsOnly.ehWindowError_nonneg` (`:96`), which bounds it BELOW by `0`.
  That is the wrong direction. With no upper bound, `1/8 − ehWindowError` may be negative, and then
  every one of those four conclusions is implied by non-negativity of the mass alone — vacuity shape
  (e), at the headline.

  ⚠ And non-negativity of the mass is now available (`ProgramAdapters/BaseComPositivity`), so the
  risk is not hypothetical: it is exactly what a reader would use to make the bound free.

  ## What is here

  §1 the general sufficient condition — a single arithmetic inequality on `(W, M, cm)` — so the bound
  is reusable at any parameter setting rather than pinned to one.
  §2 the instantiation at `EHResourcePhysNonvacuous.witnessS`, the ONLY `EHWeldSetting` in the repo
  for which `EHNoWrap` is proved (`hnw_witness`, `:132`) — together with the capstone's
  window-schedule condition `hbits`, which is what forces `wMmax = 101`. So THREE of the capstone's
  premises hold at the SAME setting and the SAME parameter tuple, which is what non-vacuity requires
  (premises satisfiable separately can still be jointly unsatisfiable).
  §3 the floor is strictly positive there, stated as the quantity the four capstones subtract.
  §4 ⚠ an attributable negative control: at other parameters the bound FAILS, so §1 is a real
  constraint and not an artefact of the definition.

  ⚠ SCOPE, stated before the theorems.  This bounds the ERROR TERM.  It does not discharge `hper`,
  the seam, or the remaining window-schedule side conditions (`hbits`, `hdvd`), and it is not a claim
  that the four capstones are jointly instantiable — only that their conclusion is not free.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibrePhysicsOnly
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourcePhysNonvacuous
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.WindowErrorBound

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess (ehWindowError)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS hnw_witness)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE GENERAL SUFFICIENT CONDITION

`ehWindowError = 2·W·√(8·M / 2^cm)` with `W` the exponent-window count and `M` the multiplier-window
count.  So `ehWindowError < 1/8` iff `8·M/2^cm < (1/(16W))²`, i.e. `2048·M·W² < 2^cm`.  §1 states
exactly that, with `W` and `M` as bound variables so any caller can supply its own counts. -/

/-- **★★★★★ ONE ARITHMETIC INEQUALITY BOUNDS THE WINDOWING ERROR.**

If the exponent windows number `W > 0`, the multiplier windows number `M`, and

    2048 · M · W²  <  2 ^ cm

then `ehWindowError S wEmax wMmax cm rest < 1/8`.

⇒ The coset-register width `cm` is the knob: the error falls like `2^(−cm/2)`, so a modest `cm`
clears the `1/8` floor with room to spare. -/
theorem ehWindowError_lt_eighth (S : EHWeldSetting) (wEmax wMmax cm rest W M : Nat)
    (hW : numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax = W)
    (hM : mulNumWin (cm + rest) wMmax = M)
    (hpos : 0 < W)
    (hkey : 2048 * M * W ^ 2 < 2 ^ cm) :
    ehWindowError S wEmax wMmax cm rest < 1 / 8 := by
  have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hpos
  have hcm : (0 : ℝ) < (2 : ℝ) ^ cm := by positivity
  -- the radicand, in closed form
  have harg : (4 : ℝ) * (1 * (2 * (M : ℝ) / 2 ^ cm)) = 8 * (M : ℝ) / 2 ^ cm := by ring
  -- the key inequality, transported to ℝ
  have hkeyR : (8 : ℝ) * (M : ℝ) / 2 ^ cm < (1 / (16 * (W : ℝ))) ^ 2 := by
    have h1 : ((2048 * M * W ^ 2 : ℕ) : ℝ) < ((2 ^ cm : ℕ) : ℝ) := by exact_mod_cast hkey
    push_cast at h1
    rw [div_pow, one_pow, div_lt_div_iff₀ hcm (by positivity : (0:ℝ) < (16 * (W : ℝ)) ^ 2)]
    nlinarith [h1, sq_nonneg ((W : ℝ)), hWR]
  have hsqrt : Real.sqrt (8 * (M : ℝ) / 2 ^ cm) < 1 / (16 * (W : ℝ)) := by
    rw [show (1 : ℝ) / (16 * (W : ℝ)) = Real.sqrt ((1 / (16 * (W : ℝ))) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) hkeyR
  show 2 * ((numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax : ℕ) : ℝ)
        * Real.sqrt (4 * (1 * (2 * ((mulNumWin (cm + rest) wMmax : ℕ) : ℝ) / 2 ^ cm))) < 1 / 8
  rw [hW, hM, harg]
  calc 2 * (W : ℝ) * Real.sqrt (8 * (M : ℝ) / 2 ^ cm)
      < 2 * (W : ℝ) * (1 / (16 * (W : ℝ))) :=
        mul_lt_mul_of_pos_left hsqrt (by positivity)
    _ = 1 / 8 := by field_simp; ring

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowErrorBound.ehWindowError_lt_eighth

/-! ## §2. ★★★★★ AT THE ONLY SETTING WHERE `EHNoWrap` IS PROVED

`EHResourcePhysNonvacuous.witnessS` has `ℓ = 3`, `m = 6`, `N = 3599`, and `hnw_witness : EHNoWrap
witnessS`.  Taking `wEmax = 9` gives one window for each exponent register (`W = 2`); taking
`wMmax = 64` with `cm + rest = 64` gives `M = 1`.  Then `2048·1·4 = 8192 < 2^40`. -/

/-- The exponent-window count at `witnessS` with `wEmax = 9` is `2` — one window per register. -/
theorem witnessS_window_counts :
    numWindows witnessS.ℓ 9 + numWindows (witnessS.ℓ + witnessS.m) 9 = 2 := by
  -- `witnessS.ℓ = 3`, `witnessS.m = 6` are structure projections, hence definitional
  show numWindows 3 9 + numWindows (3 + 6) 9 = 2
  norm_num [numWindows]

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowErrorBound.witnessS_window_counts

/-- The multiplier-window count at `wMmax = 101`, `cm + rest = 40 + 24`, is `1`. -/
theorem witnessS_mul_window_count : mulNumWin (40 + 24) 101 = 1 := by
  norm_num [mulNumWin, numWindows]

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowErrorBound.witnessS_mul_window_count

/-- ★★★★★ **AND THE SAME PARAMETERS MEET THE CAPSTONE'S WINDOW-SCHEDULE CONDITION.**

`hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits` is the hypothesis that ties the window
layout to the setting's bit-width, and it is where a joint witness is most likely to fail —
`eBaseDefaultVMul wEmax wMmax bits = 1 + 2·(wEmax+wMmax) + (2·bits+1) + bits`, so it pins
`2·(wEmax+wMmax) + 3·(cm+rest) = 412` against `witnessS.bits = 414`.

`wEmax = 9`, `wMmax = 101`, `cm + rest = 64` solves it exactly:
`1 + 2·110 + 129 + 64 = 414`. -/
theorem witnessS_hbits :
    FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 9 101 (40 + 24)
      = witnessS.bits := by
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowErrorBound.witnessS_hbits

/-- **★★★★★★ THE WINDOWING ERROR CLEARS `1/8` AT `witnessS`.**

⇒ Together with `hnw_witness` and `witnessS_hbits`, the analytic premise `EHNoWrap`, the
window-schedule condition, and a sub-`1/8` error all hold at the SAME `EHWeldSetting` and the SAME
parameter tuple. -/
theorem ehWindowError_witnessS_lt_eighth :
    ehWindowError witnessS 9 101 40 24 < 1 / 8 :=
  ehWindowError_lt_eighth witnessS 9 101 40 24 2 1
    witnessS_window_counts witnessS_mul_window_count (by norm_num) (by norm_num)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowErrorBound.ehWindowError_witnessS_lt_eighth

/-! ## §3. ★★★★★ THE ROUTE-B FLOOR IS STRICTLY POSITIVE THERE -/

/-- **★★★★★★ THE FLOOR THE FOUR CAPSTONES SUBTRACT IS STRICTLY POSITIVE.**

`0 < 1/8 − ehWindowError witnessS 9 64 40 24`.

⇒ At this setting the conclusion `1/8 − ehWindowError ≤ mass` is a POSITIVE lower bound on a Born
mass, not a statement implied by `0 ≤ mass`.  That is precisely what removes vacuity shape (e) from
`interleavedRecycled_success_fromZero_direct`, `…_physics_only`,
`ge2021_program_record_band_success` and `ge2021_frozen_program_record_band_success`. -/
theorem routeB_floor_is_positive_at_witnessS :
    0 < (1 / 8 : ℝ) - ehWindowError witnessS 9 101 40 24 := by
  have := ehWindowError_witnessS_lt_eighth
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowErrorBound.routeB_floor_is_positive_at_witnessS

/-- **★★★★★ …AND THREE OF THE CAPSTONE'S PREMISES HOLD AT THAT ONE SETTING, JOINTLY.**

`EHNoWrap witnessS`, the window-schedule condition `hbits`, and a strictly positive floor — all at
the SAME `EHWeldSetting` and the SAME `(wEmax, wMmax, cm, rest) = (9, 101, 40, 24)`.

⚠ That "jointly" is the whole point: premises satisfiable SEPARATELY can still be jointly
unsatisfiable, and this repo has shipped exactly that failure before. It is also why `wMmax` is
`101` and not a rounder number — `hbits` forces it.

⚠ SCOPE: three premises, not all of them. `hdvd`, `hper` and the seam are NOT met here, and this is
not a claim that the capstone is fully instantiable. -/
theorem witnessS_meets_the_premises :
    EHNoWrap witnessS
    ∧ FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul 9 101 (40 + 24) = witnessS.bits
    ∧ 0 < (1 / 8 : ℝ) - ehWindowError witnessS 9 101 40 24 :=
  ⟨hnw_witness, witnessS_hbits, routeB_floor_is_positive_at_witnessS⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowErrorBound.witnessS_meets_the_premises

/-! ## §4. ⚠ CONTROLS -/

/-- ⚠★★★★★ **THE BOUND IS A REAL CONSTRAINT — it FAILS at other parameters.**

At `cm = 0` the coset register gives no suppression and the error exceeds `1/8` by two orders of
magnitude: `ehWindowError witnessS 9 1 0 1 = 4·√8 > 1/8`.

⇒ §1's hypothesis `2048·M·W² < 2^cm` is doing work; `ehWindowError < 1/8` is NOT automatic, and a
capstone quoted at arbitrary parameters may still have a non-positive floor.

⚠ ATTRIBUTABLE: stated about `ehWindowError` at a concrete setting, not about `Real.sqrt` in
general. -/
theorem ehWindowError_can_exceed_an_eighth :
    (1 / 8 : ℝ) < ehWindowError witnessS 9 1 0 1 := by
  have hcount : numWindows witnessS.ℓ 9 + numWindows (witnessS.ℓ + witnessS.m) 9 = 2 :=
    witnessS_window_counts
  have hmul : mulNumWin (0 + 1) 1 = 1 := by norm_num [mulNumWin, numWindows]
  show (1 / 8 : ℝ)
      < 2 * ((numWindows witnessS.ℓ 9 + numWindows (witnessS.ℓ + witnessS.m) 9 : ℕ) : ℝ)
        * Real.sqrt (4 * (1 * (2 * ((mulNumWin (0 + 1) 1 : ℕ) : ℝ) / 2 ^ 0)))
  rw [hcount, hmul]
  have h8 : (2 : ℝ) ≤ Real.sqrt (4 * (1 * (2 * ((1 : ℕ) : ℝ) / 2 ^ 0))) := by
    rw [show (4 : ℝ) * (1 * (2 * ((1 : ℕ) : ℝ) / 2 ^ 0)) = 8 by norm_num]
    rw [show (2 : ℝ) = Real.sqrt 4 from by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  push_cast
  nlinarith [h8]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowErrorBound.ehWindowError_can_exceed_an_eighth

/-- ⚠★★★ **AND THE PRE-EXISTING BOUND POINTED THE WRONG WAY.**

`ehWindowError_nonneg` bounds the error BELOW by `0`.  Combined with `1/8 − ehWindowError ≤ mass`
that yields nothing about `mass` being positive — which is why §2 was needed.  Recorded as the
conjunction actually used, so the direction is explicit. -/
theorem nonneg_alone_gives_no_positive_floor (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) :
    0 ≤ ehWindowError S wEmax wMmax cm rest
      ∧ ¬ (∀ e : ℝ, 0 ≤ e → 0 < 1 / 8 - e) := by
  refine ⟨FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.ehWindowError_nonneg
    S wEmax wMmax cm rest, ?_⟩
  intro h
  have := h 1 (by norm_num)
  norm_num at this

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowErrorBound.nonneg_alone_gives_no_positive_floor

end

end FormalRV.Audit.GidneyEkera2021.WindowErrorBound
