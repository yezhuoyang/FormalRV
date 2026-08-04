import FormalRV.Descent.Prims
import FormalRV.Descent.LayerWeld
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `FormalRV.Descent.BandVacuity` — THE NEGATIVE RESULT, PROVED (M5)

**The certified success bound of the BANDED, T-only inverse-QFT compilation is negative.**
Not "unproven".  Negative.  This module turns that caveat into kernel-checked arithmetic.

## The three numbers this module is about

1. **The target.**  The repo's headline success bound is `probability_of_success … ≥ κ / (log₂ N)⁴`
   with `κ = 4·exp(−2)/π²` (`Shor/MainAlgorithm/QuantumAndContinuedFractions/
   ShorStatesAndHeadlineStatements.lean:91`, `κ_pos` at `:94`).  Numerically `κ ≈ 0.054854`.
2. **The error budget.**  `Descent.LayerWeld.real_QFTinv_layer_banded_error_circuit`
   (`LayerWeld.lean:280`) proves, circuit-to-circuit,
   `‖uc_eval (real_QFTinv_layer m) − uc_eval (bandedQFTinvLayer m c)‖ ≤ m · (2π/2^c)`.
   That expression is `bandEps m c` below, and §1 ANCHORS the definition to that theorem
   by `exact` — it is not a number invented here.
3. **The transfer constant.**  `Shor/ApproxTransfer.lean:320,349` transfers a state ℓ²-distance `ε`
   into the success probability with Lipschitz constant **2**: `P(compiled) ≥ P_ideal − 2·ε`.

Put together, the only lower bound the banded route can certify is

    certifiedBoundL L m c  :=  κ / L⁴  −  2 · (m · (2π/2^c)),        L = log₂ N.

## ★ §0. THE ANCHOR AUDIT (repairs the round-1 defect "S3")

An adversarial audit flagged that this file anchors its budget to
`FormalRV.SQIRPort.real_QFTinv_layer` (`QFT/IQFTDefinitions.lean:113`) while the QFT inside the
actual QPE program is `FormalRV.Framework.BaseUCom.real_QFTinv_layer` (`QPE/QPE.lean:84`) —
**two different constants** — and that the identification
`SQIRPort_inverse_qft_phase_ladder_eq_Framework` named at `IQFTDefinitions.lean:88` is only a
string inside a docstring.

Both halves of that were re-checked against the tree, and the outcome is split:

* **CONFIRMED.**  `SQIRPort_inverse_qft_phase_ladder_eq_Framework` is not a declaration anywhere;
  as of this round its only occurrences in the tree are the docstring at `IQFTDefinitions.lean:88`
  and a citation of that docstring in `Descent.WholeProgram`.  Citing it by that name is wrong.
* **REFUTED (the bridge exists, under a different name).**  `FormalRV.SQIRPort.real_QFTinv_layer`
  and `FormalRV.Framework.BaseUCom.real_QFTinv_layer` ARE proved equal, at `dim = n`, by
  `FormalRV.SQIRPort.real_QFTinv_layer_bridge` (`QFT/IQFTRecursiveArbitrary.lean:821`), on top of
  `bit_reversal_swaps_bridge` (`:763`), `inverse_qft_phase_ladder_bridge` (`:792`) and
  `real_QFTinv_layer_countdown_bridge` (`:799`).

So the fix here is a THEOREM, not a caveat: `bandEps_is_program_QFTinv_budget` (§1) states the very
same budget with `FormalRV.Framework.BaseUCom.QFTinv m` — the constant `BaseUCom.QPE` actually
inlines as its measurement basis — on the left-hand side.

**What is STILL open, stated precisely, and pinned by a theorem.**  The bridge is an equality of
`BaseUCom n` terms at `dim = n`.  The program's inverse QFT sits at a LARGER dimension: by
`program_measBasis_is_framework_layer` (§1, proved `rfl`), the measurement-basis stage of
`SQIRPort.QPE_var_lsb m anc f` is `@BaseUCom.real_QFTinv_layer (m + anc) m`, i.e. layer width `m`
inside a register of width `m + anc`.  `bandEps_is_program_QFTinv_budget` covers `anc = 0` only.
No theorem in this file, and none in the repo, transports the operator-norm budget from
`dim = m` to `dim = m + anc`.  **Every use of `certifiedBoundL` is therefore about the STANDALONE
width-`m` layer.**  That is disclosed here, in §1, and again in the HONEST SCOPE list.

## What is proved

* §1 the objects, the two anchors, the program-side pin, and monotonicity in the band `c`.
* §2 numeric facts about `κ`: `kappa_gt : 0.0547 < κ`, `kappa_lt : κ < 0.0557`,
  `kappa_lt_pi : κ < π`, `kappa_lt_two`, `shor_target_lt_two`, and the derived
  `four_pi_lt_235_kappa : 4π < 235·κ`.  All from `Real.exp_one_gt_d9`/`Real.exp_one_lt_d9` and
  `Real.pi_gt_d2`/`Real.pi_lt_d4`.  The repo's pre-existing `κ` API is `κ_pos` alone.
* §3 **`band_le_two_bound_negative`** — for every `L ≥ 1`, `m ≥ 1`, `c ≤ 2` the bound is `< 0`;
  and the strictly stronger **`band_le_seven_bound_negative`** — the same for every `c ≤ 7`.
  Combined in `cliffordT_band_certifies_nothing` with the repo's own
  `LayerWeld.bandedQFTinvLayer_isCliffordT` (which needs exactly `c ≤ 2`), this says:
  **on the fault-tolerant, T-only band the compiled layer is genuinely Clifford+T and the
  certified success bound is genuinely negative.**
* §4 **`band_needed`** — the exact positivity criterion, an `iff`:
  `0 < certifiedBoundL L m c ↔ 4π·m·L⁴ < κ·2^c`.  Hence the threshold
  `2^c > 4π·m·L⁴/κ ≈ 229.11·m·L⁴`, over-approximated by the kernel-computable
  `thresholdNat m L = 235·m·L⁴` (`four_pi_lt_235_kappa` is what makes that over-approximation
  sound), giving `threshold_sufficient`.
* §5 **`positive_bound_forces_band_ge_eight`** — any positive certified bound forces `c ≥ 8` —
  and **`band_positive_retains_nonRAngle_rung`**, which names the ACTUAL compiler: at `c ≥ 8` the
  repo's `AQFTCompile.compileRot` demonstrably EMITS the distance-2 rung of
  `LadderIdentify.ladderRots`, and that rung's discrete angle is denoted by no single `RAngle`
  (`Prims.QFTinv_rung_not_representable`, reused — not re-derived).
* §6 numeric instances: `N = 15` (`log₂ 15 = 3`), `m = 8` — band 18 certifies, **no band ≤ 17
  does** (`min_certifying_band_N15_m8`); at the IR-cap band `c = 3` the certified bound is
  pinned to `≈ −12.5657` (`certified_bound_at_N15_m8_c3`).  RSA scale `L = 2048`, `m = 4096` —
  band 64 certifies, **no band ≤ 63 does** (`min_certifying_band_L2048_m4096`).
* §7 **robustness**: the crude operator-norm threshold is LOOSE, and the negative result does not
  depend on it.  See the paragraph below.
* §8 a joint non-degeneracy witness.
* §9 the export surface `Descent.WholeProgram` consumes.

## ★ §7 in prose — WHY THE NEGATIVE RESULT IS NOT AN ARTIFACT OF A LOOSE BOUND

`certifiedBoundL` composes a worst-case OPERATOR-NORM error with a Lipschitz-2 transfer.  That is
a crude route and it is known to be crude: Coppersmith (1994, "An approximate Fourier transform
useful in quantum factoring", IBM RC 19642) and Barenco–Ekert–Suominen–Törmä (1996,
*Phys. Rev. A* **54** 139) analyse the SUCCESS PROBABILITY of the banded QFT directly and find
that a band of `≈ log₂ m + O(1)` already suffices — about `15` at `m = 4096`, versus the `64` the
operator-norm route demands here.  A reader is entitled to ask whether the negative result is
merely the looseness talking.

It is not, and §7 says why with a theorem.  The obstruction is not the SIZE of the threshold, it
is that the threshold lies OUTSIDE the angle IR at all.  Write `litBand m := Nat.log₂ m + 3` for
the literature-style band (**transcribed from those two papers; NOT derived in this repo, and no
theorem here proves it suffices**).  Then `litBand_retains_nonRAngle_rung` shows that at `litBand m`
— for every `m ≥ 3`, hence at every scale, `15` at RSA-2048 included — the repo's own compiler
still emits the distance-2 rung, whose required discrete angle `π/2⁴` no single `RAngle` denotes.
So both thresholds, the crude `64` and the tight `15`, are above the IR cap.  Replacing the crude
analysis by the tight one moves the number and does not move the conclusion.

**A correction to the framing, while we are here.**  The IR cap is `c ≤ 2`, not `c ≤ 3`.  Two
independent places in the repo draw it there: `AQFTCompile`'s own header (`AQFTCompile.lean:12-17`
— "a ladder rotation is exactly Clifford+T iff `m ≤ 1`", and `compileRot` keeps exactly `m < c`),
and `LayerWeld.bandedQFTinvLayer_isCliffordT`, whose hypothesis is literally `c ≤ 2`.  Since the
negative result is proved here for every `c ≤ 7`, the conclusion survives any of the readings
`c ≤ 2`, `c ≤ 3`, `c ≤ 4` — which is the point of proving it at 7 rather than at 2.

## Why it matters

M4 (the whole program, QFT included, in PPM, succeeding) cannot be closed by taking the existing
banded compiler and being more careful.  `band_le_seven_bound_negative` says the T-only band's
certificate is negative; `positive_bound_forces_band_ge_eight` + `band_positive_retains_nonRAngle_rung`
say every certifying band makes the compiler emit rungs at angles outside `RAngle`.  So M4
genuinely requires **both** the depth-parametric angle IR (M3) **and** a named synthesis contract
in the `PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:60 CliffordTToPPMProgContract` style.

## ⚠ HONEST SCOPE — read before citing any of this

* **`certifiedBoundL` is an EXPRESSION, not a theorem.**  Nothing here proves that
  `probability_of_success` of any compiled program is `≥ certifiedBoundL L m c`.  That chain
  (state-level transfer M1, operator-norm→state bridge M2, whole-program composition M4) is NOT
  in this file and NOT in the repo yet.  This module reasons about the arithmetic of the bound
  that chain would produce, with the two constants (`bandEps`, the Lipschitz factor 2) taken from
  the theorems cited above.  Only `bandEps` is anchored to repo theorems (§1); the factor 2 and
  the `κ/L⁴` target are transcribed from `ApproxTransfer.lean:349` and `Verifier/ShorSpec.lean:43`
  and are NOT re-derived here.
* **★ THE ANCHOR IS THE STANDALONE WIDTH-`m` LAYER, NOT THE LAYER INSIDE THE PROGRAM.**  §1 proves
  the budget for BOTH `SQIRPort.real_QFTinv_layer m` and `BaseUCom.QFTinv m` — but both at
  `dim = m`.  `program_measBasis_is_framework_layer` shows the program's copy is
  `@BaseUCom.real_QFTinv_layer (m + anc) m`, at `dim = m + anc`.  The dimension-embedding step is
  NOT proved here or anywhere in the repo.  Do not read any theorem in this file as a statement
  about the QFT inside `QPE_var_lsb` unless `anc = 0`.
* **A negative certified bound is NOT a proof that the compiled program fails.**  It is a proof
  that *this* route yields no information: the conclusion `P ≥ (negative)` is true but empty.
  A sharper analysis, or a synthesis contract, could still certify success at `c ≤ 2`.  The claim
  is exactly "the fault-tolerant T-only IR ALONE cannot certify success by this route", not
  "the T-only IR cannot succeed".
* **The `RAngle` escape is at the SINGLE-ANGLE level.**  `Prims.QFTinv_rung_not_representable`
  (and its own honest-scope note, `Prims.lean:33-38`) rules out a single `RAngle` denoting the
  rung's angle.  It does NOT rule out a SEQUENCE of `RAngle` rotations realising that phase.
  §5 and §7 inherit exactly that scope and no more.
* **The angle convention is the one `Prims` §3.2 fixes, and it costs two powers of two.**  A ladder
  rung at distance `d` is `controlled_Rz(−π/2^d)`; the discrete angle its Clifford+T decomposition
  needs is `π/2^(d+2)` in the full-angle Litinski convention `RAngle.val` uses.  So "the compiler
  retains distance `d`" pairs with "`π/2^(d+2)` is not an `RAngle`", i.e. with `d ≥ 2` — NOT with
  `d ≥ 4`.  Round 1 of this file stated a `d ≥ 4` version and thereby understated the obstruction
  by two levels; that theorem is deleted and `Prims.QFTinv_rung_not_representable` is cited
  directly.
* **`litBand` is TRANSCRIBED, not derived.**  Nothing here proves that a band of `log₂ m + 3`
  suffices for success.  `litBand` is used only as a NUMBER, to show the conclusion of §5 is
  insensitive to which threshold one believes.
* **`bandEps m c = m · (2π/2^c)` is the budget for the QFT LAYER ONLY.**  The other three Shor
  stages are exact in the repo's compilation (`ShorCapstone.lean §A`), so this is the whole
  program's budget only under that reading; the whole-program composition theorem does not exist
  yet, so treat `m·(2π/2^c)` as a LOWER bound on the true whole-program budget.  Every negative
  result here is therefore conservative in the right direction (a bigger budget is more negative);
  every POSITIVE result (§6's `certified_at_*`) is a statement about `certifiedBoundL` and NOT a
  claim that band 18 or band 64 certifies the real program.
* **`m` is the inverse-QFT LAYER WIDTH.**  In `QPE_var_lsb m anc f` that is also the phase-register
  width, but see the anchor bullet above: the register the layer is embedded in has width
  `m + anc`, and this file's theorems live at `dim = m`.  `L = Nat.log2 N` matches the repo's
  headline (`Nat.log2`, not `Real.logb`).
* The `#guard`s in §6 are Nat-level checks of `thresholdNat`; they certify the *sufficient*
  side only, via `threshold_sufficient`.  The *necessary* side (no band ≤ 17, resp. ≤ 63) is
  proved as real-number theorems via `certifiedBoundL_mono`, not guarded.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace FormalRV.Descent.BandVacuity

open FormalRV.SQIRPort (κ κ_pos)
open FormalRV.PauliRotation (RAngle)
open FormalRV.Framework
open FormalRV.Framework.CliffordTRotations (IsCliffordT)
open FormalRV.Framework.AQFTCompile (PhaseRot compileRot)
open FormalRV.Descent.LadderIdentify (ladderRots)
open scoped Matrix.Norms.L2Operator

/-! ## §1. THE OBJECTS, THE TWO ANCHORS, AND THE PROGRAM-SIDE PIN

`bandEps m c` is not a number chosen to make a point: `bandEps_is_layerweld_budget` discharges
the repo's own circuit-to-circuit banded-QFT error theorem *by `exact`*, so the definition is
pinned to `LayerWeld.real_QFTinv_layer_banded_error_circuit` and cannot drift.
`bandEps_is_program_QFTinv_budget` then re-anchors it to the constant the QPE program's
measurement basis really is — see §0. -/

/-- The compiled inverse-QFT layer's operator-norm error budget at band cutoff `c`, for an
`m`-wire QFT.  Anchored below (twice). -/
noncomputable def bandEps (m c : Nat) : ℝ := (m : ℝ) * (2 * Real.pi / 2 ^ c)

/-- **★ ANCHOR 1 (SQIRPort side).**  `bandEps m c` IS the budget `Descent.LayerWeld` proves, with
a real `BaseUCom m` on both sides.  Proof is the repo theorem itself, applied. -/
theorem bandEps_is_layerweld_budget (m c : Nat) (hm : 0 < m) (hc : 1 ≤ c) :
    ‖(uc_eval (FormalRV.SQIRPort.real_QFTinv_layer m : BaseUCom m) : Square m)
        - uc_eval (FormalRV.Descent.LayerWeld.bandedQFTinvLayer m c)‖ ≤ bandEps m c :=
  FormalRV.Descent.LayerWeld.real_QFTinv_layer_banded_error_circuit m c hm hc

/-- **★★ ANCHOR 2 (framework side) — THE S3 REPAIR.**  The SAME budget, stated against
`FormalRV.Framework.BaseUCom.QFTinv m`, which is by definition
`@FormalRV.Framework.BaseUCom.real_QFTinv_layer m m` (`QPE/QPE.lean:104`) and is the constant
`BaseUCom.QPE` inlines as its measurement basis (`QPE/QPE.lean:251`).

The two `real_QFTinv_layer` constants really are different declarations; what closes the gap is
the repo's own `FormalRV.SQIRPort.real_QFTinv_layer_bridge`
(`QFT/IQFTRecursiveArbitrary.lean:821`), reused, not re-proved.

⚠ `dim = m` on both sides.  The program embeds this layer at `dim = m + anc` — see
`program_measBasis_is_framework_layer` and the HONEST SCOPE list. -/
theorem bandEps_is_program_QFTinv_budget (m c : Nat) (hm : 0 < m) (hc : 1 ≤ c) :
    ‖(uc_eval (FormalRV.Framework.BaseUCom.QFTinv m : BaseUCom m) : Square m)
        - uc_eval (FormalRV.Descent.LayerWeld.bandedQFTinvLayer m c)‖ ≤ bandEps m c := by
  show ‖(uc_eval (@FormalRV.Framework.BaseUCom.real_QFTinv_layer m m : BaseUCom m) : Square m)
        - _‖ ≤ _
  rw [← FormalRV.SQIRPort.real_QFTinv_layer_bridge m]
  exact bandEps_is_layerweld_budget m c hm hc

/-- **★ THE RESIDUAL GAP, AS A THEOREM RATHER THAN A CAVEAT.**  The measurement basis of the
program's QPE is `@BaseUCom.real_QFTinv_layer (m + anc) m`: layer width `m`, ambient dimension
`m + anc`.  `bandEps_is_program_QFTinv_budget` is stated at ambient dimension `m`, so it applies
to the program's own copy only when `anc = 0`.  Proved by `rfl`, so the identification of the
three QPE stages is definitional and cannot drift. -/
theorem program_measBasis_is_framework_layer (m anc : Nat) (f : Nat → BaseUCom anc) :
    FormalRV.SQIRPort.QPE_var_lsb m anc f
      = UCom.seq (BaseUCom.npar_H m)
          (UCom.seq
            (BaseUCom.controlled_powers
              (fun i => FormalRV.SQIRPort.map_qubits (fun q => m + q)
                          (f (FormalRV.SQIRPort.revIndex m i))) m)
            (@FormalRV.Framework.BaseUCom.real_QFTinv_layer (m + anc) m)) := rfl

/-- The certified success lower bound of the banded route, at `L = log₂ N`: the ideal target
`κ/L⁴` minus the Lipschitz-2 transfer of the band budget.  **An expression, not a theorem** —
see the header's HONEST SCOPE. -/
noncomputable def certifiedBoundL (L m c : Nat) : ℝ := κ / (L : ℝ) ^ 4 - 2 * bandEps m c

/-- The same, indexed by the modulus `N` the way the repo's headline is. -/
noncomputable def certifiedBound (N m c : Nat) : ℝ := certifiedBoundL (Nat.log2 N) m c

/-- Widening the band never increases the budget. -/
theorem bandEps_antitone (m : Nat) {c c' : Nat} (h : c ≤ c') : bandEps m c' ≤ bandEps m c := by
  unfold bandEps
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  have h1 : ((2:ℝ) ^ c) ≤ 2 ^ c' := pow_le_pow_right₀ (by norm_num) h
  have h2 : (0:ℝ) < (2:ℝ) ^ c := by positivity
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le h2 h1) (Nat.cast_nonneg m)

/-- **★ MONOTONICITY IN THE BAND.**  Widening the band never decreases the certified bound.
This is what upgrades a single failing instance (`c = 17`) into "no band `≤ 17` certifies". -/
theorem certifiedBoundL_mono (L m : Nat) {c c' : Nat} (h : c ≤ c') :
    certifiedBoundL L m c ≤ certifiedBoundL L m c' := by
  unfold certifiedBoundL
  have := bandEps_antitone m h
  linarith

/-- `bandEps` at any band `c ≤ k` is at least the single-wire budget at `k`. -/
theorem bandEps_ge_at (m c k : Nat) (hm : 1 ≤ m) (hc : c ≤ k) :
    2 * Real.pi / 2 ^ k ≤ bandEps m c := by
  have h1 : bandEps 1 k ≤ bandEps m c := by
    refine le_trans (bandEps_antitone 1 hc) ?_
    unfold bandEps
    have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hpos : (0:ℝ) < 2 * Real.pi / 2 ^ c := by positivity
    nlinarith
  simpa [bandEps] using h1

/-! ## §2. THE NUMERIC FACTS ABOUT `κ = 4·exp(−2)/π²`

The repo's pre-existing `κ` API is `κ_pos` alone (`ShorStatesAndHeadlineStatements.lean:94`);
every numeric bound below is derived here from Mathlib's `exp 1` and `π` bounds — nothing is
asserted. -/

/-- `exp 2 = exp 1 · exp 1`, so Mathlib's `exp 1` bounds transfer. -/
theorem exp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
  rw [← Real.exp_add]; norm_num

/-- `e² < 7.3984` (from `e < 2.72`). -/
theorem exp2_lt : Real.exp 2 < 7.3984 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [exp2_eq]; nlinarith

/-- `7.3441 < e²` (from `2.71 < e`). -/
theorem exp2_gt : (7.3441 : ℝ) < Real.exp 2 := by
  have h1 : (2.71:ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [exp2_eq]; nlinarith

/-- `κ = 4/(e²·π²)` — the reciprocal form the numeric bounds are easiest in. -/
theorem kappa_eq_inv : κ = 4 / (Real.exp 2 * Real.pi ^ 2) := by
  unfold FormalRV.SQIRPort.κ
  rw [Real.exp_neg]
  field_simp

/-- `0.0547 < κ` (true value `≈ 0.0548493`). -/
theorem kappa_gt : (0.0547 : ℝ) < κ := by
  have hp : Real.pi < 3.1416 := Real.pi_lt_d4
  have hp0 : (0:ℝ) < Real.pi := Real.pi_pos
  have he : Real.exp 2 < 7.3984 := exp2_lt
  have he0 : (0:ℝ) < Real.exp 2 := Real.exp_pos 2
  have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith
  have hpi2' : (0:ℝ) < Real.pi ^ 2 := by positivity
  rw [kappa_eq_inv, lt_div_iff₀ (by positivity)]
  nlinarith

/-- `κ < 0.0557` (true value `≈ 0.0548493`). -/
theorem kappa_lt : κ < 0.0557 := by
  have hp : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hp0 : (0:ℝ) < Real.pi := Real.pi_pos
  have he : (7.3441:ℝ) < Real.exp 2 := exp2_gt
  have he0 : (0:ℝ) < Real.exp 2 := Real.exp_pos 2
  have hpi2 : (9.8596:ℝ) < Real.pi ^ 2 := by nlinarith
  rw [kappa_eq_inv, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **★ `κ < π`** — the single inequality behind the whole negative result of §3: the ideal
target can never pay for even ONE half-turn of band error. -/
theorem kappa_lt_pi : κ < Real.pi := by
  have h1 := kappa_lt
  have h2 := Real.pi_gt_d2
  linarith

/-- `κ < 2` — the crude ceiling `Descent.WholeProgram` §7 needs. -/
theorem kappa_lt_two : κ < 2 := by
  have := kappa_lt; linarith

/-- `4π < 235·κ`, i.e. `4π/κ < 235`.  This is exactly what makes the kernel-computable
over-approximation `thresholdNat m L = 235·m·L⁴` a SOUND sufficient condition (§4).
The true ratio is `4π/κ ≈ 229.108`. -/
theorem four_pi_lt_235_kappa : 4 * Real.pi < 235 * κ := by
  have hp : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk : (0.0547:ℝ) < κ := kappa_gt
  linarith

/-! ## §3. ★★★ THE NEGATIVE RESULT: THE T-ONLY BAND CERTIFIES NOTHING -/

/-- `N ≥ 2 ⇒ log₂ N ≥ 1`, so the target `κ/L⁴` is never larger than `κ`. -/
theorem one_le_log2 (N : Nat) (hN : 2 ≤ N) : 1 ≤ Nat.log2 N :=
  (Nat.le_log2 (by omega)).mpr (by simpa using hN)

/-- The ideal target is at most `κ` itself, for every `L ≥ 1`. -/
theorem target_le_kappa (L : Nat) (hL : 1 ≤ L) : κ / (L : ℝ) ^ 4 ≤ κ := by
  have h1 : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have h4 : (1:ℝ) ≤ (L:ℝ) ^ 4 := one_le_pow₀ h1
  exact div_le_self κ_pos.le h4

/-- The Shor success target is below the crude ceiling `2` at every `N ≥ 2`.
(Export for `Descent.WholeProgram` §7.) -/
theorem shor_target_lt_two (N : Nat) (hN : 2 ≤ N) : κ / (Nat.log2 N : ℝ) ^ 4 < 2 := by
  have h1 := target_le_kappa (Nat.log2 N) (one_le_log2 N hN)
  have h2 := kappa_lt_two
  linarith

/-- **★★ THE GENERAL SHAPE OF THE OBSTRUCTION, IN ITS SHARPEST FORM.**  A Lipschitz-2 transfer of
a state-distance budget `ε` is already vacuous as soon as `2ε` exceeds the *undivided* target `κ`.
Everything negative in this file is an instance of this one line. -/
theorem bound_negative_of_kappa_lt (L : Nat) (hL : 1 ≤ L) (eps : ℝ) (h : κ < 2 * eps) :
    κ / (L : ℝ) ^ 4 - 2 * eps < 0 := by
  have := target_le_kappa L hL
  linarith

/-- The `ε ≥ π/2` corollary: `π/2` is a tiny budget by the standards of an inverse QFT, and the
target `κ/L⁴ < κ ≈ 0.055` simply cannot pay for it. -/
theorem transfer_bound_negative_of_eps (L : Nat) (hL : 1 ≤ L) (eps : ℝ)
    (heps : Real.pi / 2 ≤ eps) : κ / (L : ℝ) ^ 4 - 2 * eps < 0 := by
  refine bound_negative_of_kappa_lt L hL eps ?_
  have := kappa_lt_pi
  linarith

/-- At the Clifford+T band `c ≤ 2` the budget is at least `2π/2² = π/2`, for any `m ≥ 1`. -/
theorem bandEps_ge_pi_div_two (m c : Nat) (hm : 1 ≤ m) (hc : c ≤ 2) :
    Real.pi / 2 ≤ bandEps m c := by
  have h := bandEps_ge_at m c 2 hm hc
  have he : (2:ℝ) * Real.pi / 2 ^ 2 = Real.pi / 2 := by ring
  rw [he] at h
  exact h

/-- At the Clifford+T band the budget is at least `1` — the form `Descent.WholeProgram` §7 used.
(Weaker than `bandEps_ge_pi_div_two`; exported for drop-in compatibility.) -/
theorem cliffordT_band_budget_ge_one (m c : Nat) (hm : 1 ≤ m) (hc : c ≤ 2) :
    (1:ℝ) ≤ bandEps m c := by
  have h := bandEps_ge_pi_div_two m c hm hc
  have hp := Real.pi_gt_d2
  linarith

/-- **★★★ THE HEADLINE (M5).**  At the fault-tolerant, T-only band `c ≤ 2` the certified lower
bound is STRICTLY NEGATIVE, for every width `m ≥ 1` and every `L ≥ 1` — i.e. for every modulus.
There is no modulus, and no phase-register width, at which the banded Clifford+T route certifies
anything.  (`≥ (negative)` is a true but empty conclusion; see the header's HONEST SCOPE.) -/
theorem band_le_two_bound_negative (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m) (hc : c ≤ 2) :
    certifiedBoundL L m c < 0 :=
  transfer_bound_negative_of_eps L hL _ (bandEps_ge_pi_div_two m c hm hc)

/-- **★★★ THE HEADLINE, WIDENED TO `c ≤ 7` — THE ROBUSTNESS MARGIN.**  The certified bound is
negative on a band range six wider than the Clifford+T cap.  Reason: at `c ≤ 7` the budget is at
least `2π/128`, so `2ε ≥ π/32 > 0.098 > 0.0557 > κ`.

This is what makes the conclusion independent of exactly where one draws the IR cap.  The repo
draws it at `c ≤ 2` (`LayerWeld.bandedQFTinvLayer_isCliffordT`); readings of `3` or `4` circulate;
all of them are inside this theorem. -/
theorem band_le_seven_bound_negative (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m) (hc : c ≤ 7) :
    certifiedBoundL L m c < 0 := by
  refine bound_negative_of_kappa_lt L hL _ ?_
  have h := bandEps_ge_at m c 7 hm hc
  have hk := kappa_lt
  have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have he : (2:ℝ) * Real.pi / 2 ^ 7 = 2 * Real.pi / 128 := by norm_num
  rw [he] at h
  linarith

/-- The same, indexed by the modulus `N ≥ 2`. -/
theorem band_le_two_bound_negative_N (N m c : Nat) (hN : 2 ≤ N) (hm : 1 ≤ m) (hc : c ≤ 2) :
    certifiedBound N m c < 0 :=
  band_le_two_bound_negative _ m c (one_le_log2 N hN) hm hc

/-- **★ THE CANONICAL NEGATIVE STATEMENT, IN THE ε-FORM `Descent.WholeProgram` CONSUMES.**
At the exactly-Clifford+T band `c ≤ 2`, with at least one phase wire and any modulus `N ≥ 2`,
any transferred budget `ε` at least as large as the layer's own budget makes the certified
success bound strictly negative.

This is the single canonical home for the result; `WholeProgram`'s round-1 copy
(`tOnly_certified_bound_negative` there) is the same theorem and is being deleted in favour of
this one.  Note `bandEps m c` is *definitionally* `(m : ℝ) * (2 * Real.pi / 2 ^ c)`, so a call
site phrased in the raw form still typechecks against this hypothesis. -/
theorem tOnly_certified_bound_negative (N m c : Nat) (ε : ℝ)
    (hN : 2 ≤ N) (hm : 1 ≤ m) (hc : c ≤ 2) (hε : bandEps m c ≤ ε) :
    κ / (Nat.log2 N : ℝ) ^ 4 - 2 * ε < 0 := by
  refine transfer_bound_negative_of_eps (Nat.log2 N) (one_le_log2 N hN) ε ?_
  exact le_trans (bandEps_ge_pi_div_two m c hm hc) hε

/-- **★★★ THE TWO CLAIMS, SIDE BY SIDE, AT THE SAME `c`.**  On the band where the repo's own
compiled layer is *provably* Clifford+T (`LayerWeld.bandedQFTinvLayer_isCliffordT`, which needs
exactly `c ≤ 2`), the certified success bound is *provably* negative.  This is the M5 deliverable:
**the fault-tolerant T-only IR alone cannot certify success.** -/
theorem cliffordT_band_certifies_nothing (N m c : Nat) (hN : 2 ≤ N) (hm : 1 ≤ m) (hc : c ≤ 2) :
    IsCliffordT (FormalRV.Descent.LayerWeld.bandedQFTinvLayer m c)
      ∧ certifiedBound N m c < 0 :=
  ⟨FormalRV.Descent.LayerWeld.bandedQFTinvLayer_isCliffordT m c hc,
   band_le_two_bound_negative_N N m c hN hm hc⟩

/-! ## §4. THE THRESHOLD BAND -/

/-- `2·bandEps m c = 4π·m/2^c`. -/
theorem two_bandEps_eq (m c : Nat) :
    2 * bandEps m c = 4 * Real.pi * (m : ℝ) / 2 ^ c := by
  unfold bandEps
  have : (0:ℝ) < (2:ℝ) ^ c := by positivity
  field_simp
  ring

/-- **★★ THE EXACT POSITIVITY CRITERION.**  For `L ≥ 1`,

    0 < κ/L⁴ − 2·m·(2π/2^c)   ⟺   4π·m·L⁴ < κ·2^c,

equivalently `2^c > (4π/κ)·m·L⁴ ≈ 229.108·m·L⁴`.  An `iff`, so it is also the *necessary*
condition — §6 uses the `←` direction to prove bands 17 and 63 fail. -/
theorem band_needed (L m c : Nat) (hL : 1 ≤ L) :
    0 < certifiedBoundL L m c ↔ 4 * Real.pi * (m : ℝ) * (L : ℝ) ^ 4 < κ * 2 ^ c := by
  have hL1 : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have hL4 : (0:ℝ) < (L:ℝ) ^ 4 := by positivity
  have hpow : (0:ℝ) < (2:ℝ) ^ c := by positivity
  rw [certifiedBoundL, two_bandEps_eq, sub_pos, div_lt_div_iff₀ hpow hL4]

/-- Kernel-computable over-approximation of the real threshold `(4π/κ)·m·L⁴`.  Sound because
`four_pi_lt_235_kappa`. -/
def thresholdNat (m L : Nat) : Nat := 235 * m * L ^ 4

theorem one_le_mul_pow (L m : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (1:ℝ) ≤ (m:ℝ) * (L:ℝ) ^ 4 := by
  have hL1 : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hL4 : (1:ℝ) ≤ (L:ℝ) ^ 4 := one_le_pow₀ hL1
  nlinarith

/-- **★ THE SUFFICIENT CONDITION, DECIDABLE.**  `235·m·L⁴ ≤ 2^c` (a `Nat` inequality, so `decide`
closes it at any concrete instance) implies the certified bound is positive. -/
theorem threshold_sufficient (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (h : thresholdNat m L ≤ 2 ^ c) : 0 < certifiedBoundL L m c := by
  rw [band_needed L m c hL]
  have hk := κ_pos
  have h4 := four_pi_lt_235_kappa
  have hmL : (1:ℝ) ≤ (m:ℝ) * (L:ℝ) ^ 4 := one_le_mul_pow L m hL hm
  have hcast : (235:ℝ) * (m:ℝ) * (L:ℝ) ^ 4 ≤ (2:ℝ) ^ c := by
    have h' : ((thresholdNat m L : Nat) : ℝ) ≤ ((2 ^ c : Nat) : ℝ) := by exact_mod_cast h
    unfold thresholdNat at h'
    push_cast at h'
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hcast hk.le,
    mul_lt_mul_of_pos_right h4 (show (0:ℝ) < (m:ℝ) * (L:ℝ) ^ 4 by linarith)]

/-! ## §5. EVERY CERTIFYING BAND MAKES THE COMPILER EMIT A NON-`RAngle` RUNG

Round 1 stated the conclusion of this section as an abstract "`∃ e, 4 ≤ e ∧ e < c ∧ …`" with no
compiler in the statement, and with the depth-to-angle conversion off by the two powers of two
that `Prims` §3.2 fixes.  Both defects are repaired here: the statements now mention
`AQFTCompile.compileRot` and `LadderIdentify.ladderRots` by name, and the non-representability
side is `Prims.QFTinv_rung_not_representable` — reused, not re-derived. -/

/-- **★★ THE BAND MUST REACH AT LEAST 8.**  A positive certified bound forces `c ≥ 8`, because
`4π ≤ 4π·m·L⁴ < κ·2^c < 0.0557·2^c`, and `2^7 = 128` gives only `0.0557·128 ≈ 7.13 < 4π ≈ 12.57`.
In particular a certifying band is never the Clifford+T band `c ≤ 2`. -/
theorem positive_bound_forces_band_ge_eight (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hpos : 0 < certifiedBoundL L m c) : 8 ≤ c := by
  by_contra hcon
  exact absurd hpos (not_lt.mpr (band_le_seven_bound_negative L m c hL hm (by omega)).le)

/-- Contrapositive convenience: a certifying band is not a Clifford+T band. -/
theorem certifying_band_not_cliffordT (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hpos : 0 < certifiedBoundL L m c) : ¬ (c ≤ 2) := by
  have := positive_bound_forces_band_ge_eight L m c hL hm hpos
  omega

/-- **THE COMPILER KEEPS EVERYTHING STRICTLY BELOW THE CUTOFF.**  `AQFTCompile.compileRot c r`
emits the real `controlled_Rz` at angle `−π/2^(r.m)` exactly when `r.m < c`.  One `if_pos`; stated
because "retains" is the word §5's headline uses and it should denote a repo function, not a mood. -/
theorem compileRot_keeps {dim : Nat} (c : Nat) (r : PhaseRot) (h : r.m < c) :
    (compileRot c r : BaseUCom dim)
      = BaseUCom.controlled_Rz r.q r.t (-(Real.pi / 2 ^ r.m)) := by
  unfold compileRot; rw [if_pos h]

/-- …and drops everything at or above it.  The other half of the same `if`. -/
theorem compileRot_drops {dim : Nat} (c : Nat) (r : PhaseRot) (h : c ≤ r.m) :
    (compileRot c r : BaseUCom dim) = BaseUCom.SKIP := by
  unfold compileRot; rw [if_neg (by omega)]

/-- The rung at distance `e ≥ 1` from target `t` really is in the ladder list, whenever the wire
`t + e` exists.  (`ladderRots n t` is `List.range' (t+1) (n−t−1)` mapped to `⟨k, t, k−t⟩`.) -/
theorem mem_ladderRots (n t e : Nat) (he : 1 ≤ e) (h : t + e < n) :
    (⟨t + e, t, e⟩ : PhaseRot) ∈ ladderRots n t := by
  unfold ladderRots
  refine List.mem_map.mpr ⟨t + e, ?_, ?_⟩
  · rw [List.mem_range']; exact ⟨e - 1, by omega, by omega⟩
  · simp

/-- **★★ THE REUSABLE RETENTION LEMMA.**  At band `c`, for every retained distance `e` with
`2 ≤ e < c` and every target `t` with the wire `t + e` in range: the rung is in the ladder list,
the compiler EMITS it (it is not dropped), and the discrete angle its Clifford+T decomposition
needs — `π/2^(e+2)` in the full-angle convention `RAngle.val` uses (`Prims` §3.2) — is denoted by
no single `RAngle`.

⚠ SCOPE: single-angle only; a SEQUENCE of `RAngle` rotations is not ruled out
(`Prims.lean:33-38`). -/
theorem compiler_retains_nonRAngle_rung {dim : Nat} (n t c e : Nat) (he : 2 ≤ e) (hec : e < c)
    (hn : t + e < n) :
    (⟨t + e, t, e⟩ : PhaseRot) ∈ ladderRots n t
      ∧ (compileRot c (⟨t + e, t, e⟩ : PhaseRot) : BaseUCom dim)
          = BaseUCom.controlled_Rz (t + e) t (-(Real.pi / 2 ^ e))
      ∧ ∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (e + 2) :=
  ⟨mem_ladderRots n t e (by omega) hn, compileRot_keeps c _ hec,
   FormalRV.Descent.Prims.QFTinv_rung_not_representable e he⟩

/-- **★★★ WHY M4 NEEDS THE DEPTH-PARAMETRIC IR — NOW WITH THE COMPILER IN THE STATEMENT.**
Every band that certifies anything has `c ≥ 8`; therefore, on any inverse-QFT layer wide enough to
have a distance-2 rung (`t + 2 < n`), `AQFTCompile.compileRot` at that band demonstrably EMITS
`controlled_Rz (t+2) t (−π/4)`, whose required discrete angle `π/2⁴` no single `RAngle` denotes.
So the certifying regime is *disjoint* from the regime the current 4-element angle IR can express:
closing M4 requires the depth-parametric angle type, plus a synthesis contract for the T-only
realization.

(Renamed from round 1's `band_positive_retains_nonRAngle_depth`, whose statement mentioned no
compiler at all and whose depth index was off by the two powers of two of `Prims` §3.2.) -/
theorem band_positive_retains_nonRAngle_rung (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hpos : 0 < certifiedBoundL L m c) (n t : Nat) (hn : t + 2 < n) :
    8 ≤ c
      ∧ (⟨t + 2, t, 2⟩ : PhaseRot) ∈ ladderRots n t
      ∧ (compileRot c (⟨t + 2, t, 2⟩ : PhaseRot) : BaseUCom n)
          = BaseUCom.controlled_Rz (t + 2) t (-(Real.pi / 2 ^ 2))
      ∧ ∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (2 + 2) := by
  have hc := positive_bound_forces_band_ge_eight L m c hL hm hpos
  exact ⟨hc, compiler_retains_nonRAngle_rung n t c 2 (le_refl 2) (by omega) hn⟩

/-! ## §6. NUMERIC SANITY — `#guard`s FIRST, THEN THE THEOREMS

`m = 8` is the toy instance (`N = 15`, `Nat.log2 15 = 3`); `m = 4096`, `L = 2048` is RSA-2048
scale.  The guards check the Nat threshold and its separation; the theorems then use
`threshold_sufficient` (for the `≤ 2^c` side), `band_needed` (for the failing instance) and
`certifiedBoundL_mono` (to turn one failing instance into a whole failing range). -/

#guard Nat.log2 15 == 3
#guard thresholdNat 8 3 == 152280
#guard 2 ^ 17 < thresholdNat 8 3            -- 131072 < 152280 : band 17 is below threshold
#guard thresholdNat 8 3 ≤ 2 ^ 18            -- 152280 ≤ 262144 : band 18 clears it
#guard thresholdNat 4096 2048 == 16933534598913064960
#guard 2 ^ 63 < thresholdNat 4096 2048      -- band 63 is below threshold
#guard thresholdNat 4096 2048 ≤ 2 ^ 64      -- band 64 clears it

theorem log2_15 : Nat.log2 15 = 3 := by decide

/-- Toy scale `N = 15`, `m = 8`: band 18 makes the certified bound positive. -/
theorem certified_at_N15_m8_c18 : 0 < certifiedBound 15 8 18 := by
  show 0 < certifiedBoundL (Nat.log2 15) 8 18
  rw [log2_15]
  exact threshold_sufficient 3 8 18 (by norm_num) (by norm_num) (by decide)

/-- …and band 17 does NOT: `4π·8·3⁴ = 2592π ≈ 8143` while `κ·2^17 < 0.0557·131072 ≈ 7301`. -/
theorem not_certified_at_N15_m8_c17 : ¬ (0 < certifiedBoundL 3 8 17) := by
  rw [band_needed 3 8 17 (by norm_num)]
  have hk := kappa_lt
  have hpi := Real.pi_gt_d2
  have hk0 := κ_pos
  push_cast
  norm_num
  nlinarith

/-- **★ THE MINIMAL CERTIFYING BAND AT `N = 15`, `m = 8`, IS EXACTLY 18.**  No band `c ≤ 17`
certifies anything (via `certifiedBoundL_mono`), and band 18 does.  This is the "positivity needs
`c ≥ 18` at `N = 15`" claim, verified. -/
theorem min_certifying_band_N15_m8 :
    (∀ c, c ≤ 17 → ¬ (0 < certifiedBoundL 3 8 c)) ∧ 0 < certifiedBoundL 3 8 18 := by
  refine ⟨fun c hc hpos => not_certified_at_N15_m8_c17 ?_, ?_⟩
  · exact lt_of_lt_of_le hpos (certifiedBoundL_mono 3 8 hc)
  · have := certified_at_N15_m8_c18
    rwa [show certifiedBound 15 8 18 = certifiedBoundL 3 8 18 by
      show certifiedBoundL (Nat.log2 15) 8 18 = _; rw [log2_15]] at this

/-- **★★ THE QUANTITATIVE FORM AT THE IR CAP.**  At `N = 15`, `m = 8` and band `c = 3` — one step
ABOVE the repo's Clifford+T cap `c ≤ 2`, so already generous — the certified bound is not merely
negative, it is pinned to `≈ −12.5657`.  (`κ/81 ≈ 0.000677` against `4π ≈ 12.566`: the target is
four orders of magnitude too small to pay the transfer.) -/
theorem certified_bound_at_N15_m8_c3 :
    -12.5657 < certifiedBoundL 3 8 3 ∧ certifiedBoundL 3 8 3 < -12.5656 := by
  have h1 : Real.pi < 3.141593 := Real.pi_lt_d6
  have h2 : (3.141592:ℝ) < Real.pi := Real.pi_gt_d6
  have hk := kappa_lt
  have hg := kappa_gt
  have hb : certifiedBoundL 3 8 3 = κ / 81 - 4 * Real.pi := by
    unfold certifiedBoundL bandEps; norm_num; ring
  rw [hb]
  constructor <;> linarith

/-- RSA-2048 scale `L = log₂ N = 2048`, `m = 4096`: band 64 makes the bound positive. -/
theorem certified_at_L2048_m4096_c64 : 0 < certifiedBoundL 2048 4096 64 :=
  threshold_sufficient 2048 4096 64 (by norm_num) (by norm_num) (by norm_num [thresholdNat])

/-- …and band 63 does NOT. -/
theorem not_certified_at_L2048_m4096_c63 : ¬ (0 < certifiedBoundL 2048 4096 63) := by
  rw [band_needed 2048 4096 63 (by norm_num)]
  have hk := kappa_lt
  have hpi := Real.pi_gt_d2
  have hk0 := κ_pos
  push_cast
  norm_num
  nlinarith

/-- **★ THE MINIMAL CERTIFYING BAND AT RSA-2048 SCALE IS EXACTLY 64.**  No band `c ≤ 63`
certifies anything, and band 64 does.  This is the "positivity needs `c ≥ 64` at RSA-2048/`m = 4096`"
claim, verified. -/
theorem min_certifying_band_L2048_m4096 :
    (∀ c, c ≤ 63 → ¬ (0 < certifiedBoundL 2048 4096 c)) ∧ 0 < certifiedBoundL 2048 4096 64 :=
  ⟨fun _c hc hpos =>
     not_certified_at_L2048_m4096_c63 (lt_of_lt_of_le hpos (certifiedBoundL_mono 2048 4096 hc)),
   certified_at_L2048_m4096_c64⟩

/-! ## §7. ROBUSTNESS — THE CONCLUSION SURVIVES A TIGHTER ANALYSIS

`certifiedBoundL` is a crude composition (worst-case operator norm × Lipschitz 2).  Coppersmith
1994 and Barenco–Ekert–Suominen–Törmä 1996 analyse the banded QFT's SUCCESS PROBABILITY directly
and get a band of about `log₂ m + O(1)` — roughly `15` at `m = 4096`, against the `64` §6 demands.

⚠ **`litBand` is a TRANSCRIBED NUMBER, not a derived one.**  No theorem in this repo proves that a
band of `log₂ m + 3` suffices for success.  It is introduced solely so the robustness argument can
be stated as arithmetic rather than as prose. -/

/-- The literature-style band `log₂ m + 3`.  **Transcribed from Coppersmith 1994 / Barenco et al.
1996, NOT derived here** — see the section note. -/
def litBand (m : Nat) : Nat := Nat.log2 m + 3

#guard litBand 4096 == 15                   -- RSA-2048 phase register
#guard litBand 15 == 6                      -- toy scale
#guard litBand 8 == 6

/-- The literature band is always strictly above the repo's Clifford+T cap `c ≤ 2`. -/
theorem litBand_gt_cliffordT_cap (m : Nat) : 2 < litBand m := by
  unfold litBand; omega

/-- **★★★ THE ROBUSTNESS THEOREM.**  Even at the TIGHT literature band — not at the crude `64`,
but at `litBand m = log₂ m + 3`, which is `15` at RSA-2048 scale — the repo's compiler still emits
the distance-2 rung, whose required discrete angle `π/2⁴` is denoted by no single `RAngle`.

So the negative result of §5 is not an artifact of the loose operator-norm bound.  A reader who
rejects `certifiedBoundL` entirely and substitutes the best band the literature offers reaches the
same place: the required band is outside the angle IR either way.  What the loose bound costs is
the SIZE of the threshold (64 versus 15); it does not cost the conclusion.

Holds at every `m ≥ 3`, i.e. at every width for which a distance-2 rung exists at all. -/
theorem litBand_retains_nonRAngle_rung (m : Nat) (hm : 3 ≤ m) :
    2 < litBand m
      ∧ (⟨2, 0, 2⟩ : PhaseRot) ∈ ladderRots m 0
      ∧ (compileRot (litBand m) (⟨2, 0, 2⟩ : PhaseRot) : BaseUCom m)
          = BaseUCom.controlled_Rz 2 0 (-(Real.pi / 2 ^ 2))
      ∧ ∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (2 + 2) := by
  have hlit : 2 < litBand m := litBand_gt_cliffordT_cap m
  refine ⟨hlit, ?_, compileRot_keeps _ _ hlit,
    FormalRV.Descent.Prims.QFTinv_rung_not_representable 2 (le_refl 2)⟩
  simpa using mem_ladderRots m 0 2 (by omega) (by omega)

/-- The gap the robustness argument turns on, at RSA-2048 scale, as one arithmetic statement:
the Clifford+T cap is `2`, the tight literature band is `15`, and the crude band this file's
analysis demands is `64`.  All three orderings recorded so the comparison cannot be misread. -/
theorem rsa_band_ladder : 2 < litBand 4096 ∧ litBand 4096 = 15 ∧ 15 < 64 := by
  refine ⟨litBand_gt_cliffordT_cap 4096, ?_, by norm_num⟩
  decide

/-! ## §8. NON-DEGENERACY

Every hypothesis set above is jointly satisfiable, and the two regimes really are separated —
the negative theorems are not negative because the hypotheses are contradictory, and the
positive theorems are not vacuous. -/

/-- **★ THE JOINT WITNESS.**  At `N = 15`, `m = 8`: the hypotheses of
`band_le_two_bound_negative_N` are satisfied; the bound at the Clifford+T band `c = 2` is
negative; the bound at band `18` is positive; and `18 ≥ 8` as
`positive_bound_forces_band_ge_eight` demands.  So neither side is vacuous. -/
theorem band_vacuity_witness :
    2 ≤ 15 ∧ 1 ≤ 8 ∧ Nat.log2 15 = 3
      ∧ certifiedBound 15 8 2 < 0
      ∧ 0 < certifiedBound 15 8 18
      ∧ 8 ≤ 18 := by
  refine ⟨by norm_num, by norm_num, log2_15, ?_, certified_at_N15_m8_c18, by norm_num⟩
  exact band_le_two_bound_negative_N 15 8 2 (by norm_num) (by norm_num) (by norm_num)

/-- **★ THE RETENTION SIDE IS ALSO NON-VACUOUS.**  At `N = 15`, `m = 8`, band `18`, layer width
`8`, target `0`: the bound really is positive, the rung really is in the ladder, the compiler
really emits it, and its angle really is not an `RAngle`.  So
`band_positive_retains_nonRAngle_rung` fires at a concrete instance. -/
theorem retention_witness :
    0 < certifiedBoundL 3 8 18
      ∧ (⟨2, 0, 2⟩ : PhaseRot) ∈ ladderRots 8 0
      ∧ (compileRot 18 (⟨2, 0, 2⟩ : PhaseRot) : BaseUCom 8)
          = BaseUCom.controlled_Rz 2 0 (-(Real.pi / 2 ^ 2))
      ∧ ∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (2 + 2) := by
  refine ⟨min_certifying_band_N15_m8.2, ?_⟩
  have := band_positive_retains_nonRAngle_rung 3 8 18 (by norm_num) (by norm_num)
    min_certifying_band_N15_m8.2 8 0 (by norm_num)
  exact this.2

/-- The Clifford+T claim and the positivity claim are jointly unsatisfiable at fixed `c`, which
is the whole point — recorded as a theorem so it cannot be forgotten. -/
theorem cliffordT_and_certifying_incompatible (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hc : c ≤ 2) : ¬ (0 < certifiedBoundL L m c) := by
  intro hpos
  exact certifying_band_not_cliffordT L m c hL hm hpos hc

/-! ## §9. EXPORT SURFACE FOR `Descent.WholeProgram`

`WholeProgram` §7 (round 1) duplicated four results from this file — `one_le_log2` verbatim,
`kappa_lt_two`, `shor_target_lt_two`, `cliffordT_band_budget_ge_one`, and
`tOnly_certified_bound_negative` (the same statement as `band_le_two_bound_negative` in ε-form).
Neither file cited the other.  The canonical home is HERE; those copies are being deleted and
replaced by references to:

| `WholeProgram` §7 name          | canonical name here                                     |
| ------------------------------- | ------------------------------------------------------- |
| `one_le_log2`                   | `BandVacuity.one_le_log2`                               |
| `kappa_lt_two`                  | `BandVacuity.kappa_lt_two` (from the sharp `kappa_lt`)  |
| `shor_target_lt_two`            | `BandVacuity.shor_target_lt_two`                        |
| `cliffordT_band_budget_ge_one`  | `BandVacuity.cliffordT_band_budget_ge_one`              |
| `tOnly_certified_bound_negative`| `BandVacuity.tOnly_certified_bound_negative`            |

The last one is stated with hypothesis `bandEps m c ≤ ε`, which is *definitionally* the round-1
form `(m : ℝ) * (2 * Real.pi / 2 ^ c) ≤ ε`, so existing call sites need no change.  The stronger
`band_le_seven_bound_negative` is available if a wider band range is wanted. -/

/-- The export surface, as one statement, so a future edit that weakens any of the five pieces
`Descent.WholeProgram` depends on breaks HERE rather than silently there. -/
theorem wholeProgram_export_surface (N m c : Nat) (ε : ℝ)
    (hN : 2 ≤ N) (hm : 1 ≤ m) (hc : c ≤ 2) (hε : bandEps m c ≤ ε) :
    1 ≤ Nat.log2 N
      ∧ κ < 2
      ∧ κ / (Nat.log2 N : ℝ) ^ 4 < 2
      ∧ (1:ℝ) ≤ bandEps m c
      ∧ κ / (Nat.log2 N : ℝ) ^ 4 - 2 * ε < 0 :=
  ⟨one_le_log2 N hN, kappa_lt_two, shor_target_lt_two N hN,
   cliffordT_band_budget_ge_one m c hm hc,
   tOnly_certified_bound_negative N m c ε hN hm hc hε⟩

/-! ## §10. GATES -/

#verify_clean FormalRV.Descent.BandVacuity.bandEps_is_layerweld_budget
#verify_clean FormalRV.Descent.BandVacuity.bandEps_is_program_QFTinv_budget
#verify_clean FormalRV.Descent.BandVacuity.program_measBasis_is_framework_layer
#verify_clean FormalRV.Descent.BandVacuity.bandEps_antitone
#verify_clean FormalRV.Descent.BandVacuity.certifiedBoundL_mono
#verify_clean FormalRV.Descent.BandVacuity.bandEps_ge_at
#verify_clean FormalRV.Descent.BandVacuity.exp2_eq
#verify_clean FormalRV.Descent.BandVacuity.exp2_lt
#verify_clean FormalRV.Descent.BandVacuity.exp2_gt
#verify_clean FormalRV.Descent.BandVacuity.kappa_eq_inv
#verify_clean FormalRV.Descent.BandVacuity.kappa_gt
#verify_clean FormalRV.Descent.BandVacuity.kappa_lt
#verify_clean FormalRV.Descent.BandVacuity.kappa_lt_pi
#verify_clean FormalRV.Descent.BandVacuity.kappa_lt_two
#verify_clean FormalRV.Descent.BandVacuity.four_pi_lt_235_kappa
#verify_clean FormalRV.Descent.BandVacuity.one_le_log2
#verify_clean FormalRV.Descent.BandVacuity.target_le_kappa
#verify_clean FormalRV.Descent.BandVacuity.shor_target_lt_two
#verify_clean FormalRV.Descent.BandVacuity.bound_negative_of_kappa_lt
#verify_clean FormalRV.Descent.BandVacuity.transfer_bound_negative_of_eps
#verify_clean FormalRV.Descent.BandVacuity.bandEps_ge_pi_div_two
#verify_clean FormalRV.Descent.BandVacuity.cliffordT_band_budget_ge_one
#verify_clean FormalRV.Descent.BandVacuity.band_le_two_bound_negative
#verify_clean FormalRV.Descent.BandVacuity.band_le_seven_bound_negative
#verify_clean FormalRV.Descent.BandVacuity.band_le_two_bound_negative_N
#verify_clean FormalRV.Descent.BandVacuity.tOnly_certified_bound_negative
#verify_clean FormalRV.Descent.BandVacuity.cliffordT_band_certifies_nothing
#verify_clean FormalRV.Descent.BandVacuity.two_bandEps_eq
#verify_clean FormalRV.Descent.BandVacuity.band_needed
#verify_clean FormalRV.Descent.BandVacuity.one_le_mul_pow
#verify_clean FormalRV.Descent.BandVacuity.threshold_sufficient
#verify_clean FormalRV.Descent.BandVacuity.positive_bound_forces_band_ge_eight
#verify_clean FormalRV.Descent.BandVacuity.certifying_band_not_cliffordT
#verify_clean FormalRV.Descent.BandVacuity.compileRot_keeps
#verify_clean FormalRV.Descent.BandVacuity.compileRot_drops
#verify_clean FormalRV.Descent.BandVacuity.mem_ladderRots
#verify_clean FormalRV.Descent.BandVacuity.compiler_retains_nonRAngle_rung
#verify_clean FormalRV.Descent.BandVacuity.band_positive_retains_nonRAngle_rung
#verify_clean FormalRV.Descent.BandVacuity.log2_15
#verify_clean FormalRV.Descent.BandVacuity.certified_at_N15_m8_c18
#verify_clean FormalRV.Descent.BandVacuity.not_certified_at_N15_m8_c17
#verify_clean FormalRV.Descent.BandVacuity.min_certifying_band_N15_m8
#verify_clean FormalRV.Descent.BandVacuity.certified_bound_at_N15_m8_c3
#verify_clean FormalRV.Descent.BandVacuity.certified_at_L2048_m4096_c64
#verify_clean FormalRV.Descent.BandVacuity.not_certified_at_L2048_m4096_c63
#verify_clean FormalRV.Descent.BandVacuity.min_certifying_band_L2048_m4096
#verify_clean FormalRV.Descent.BandVacuity.litBand_gt_cliffordT_cap
#verify_clean FormalRV.Descent.BandVacuity.litBand_retains_nonRAngle_rung
#verify_clean FormalRV.Descent.BandVacuity.rsa_band_ladder
#verify_clean FormalRV.Descent.BandVacuity.band_vacuity_witness
#verify_clean FormalRV.Descent.BandVacuity.retention_witness
#verify_clean FormalRV.Descent.BandVacuity.cliffordT_and_certifying_incompatible
#verify_clean FormalRV.Descent.BandVacuity.wholeProgram_export_surface

end FormalRV.Descent.BandVacuity
