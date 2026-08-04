/-
  FormalRV.Descent.BandedFrameRSA
  ───────────────────────────────
  **THE PROPER-BAND POSITIVE CERTIFICATE — the band is simultaneously a genuine VARIANT and a
  STRICTLY POSITIVE lower bound, with NO ideal-side hypothesis.**

  `FrameIdealDischarge.bandedFrame_success_ge_discharged` gives, at EVERY band `c` and with the
  ideal side a THEOREM rather than a hypothesis,

      probSuccessOfState a r N (k+1) (bandedOutRev k bits N a ainv anc c (famInitCol …))
        ≥ κ / (log₂ N)⁴ − 2 · BandedC.bandedCEps (k+1) c.

  That statement is worth something only when two further things hold *at the same `(k, c)`*:

  * **POSITIVE** — `2 · bandedCEps (k+1) c < κ/(log₂ N)⁴`, so the right-hand side is `> 0`;
  * **PROPER**  — `c + 2 ≤ k + 1`, so the object is NOT the exact ladder
    (`BandedC.bandedCRots_ne_exact`), i.e. the theorem is about a genuine BANDED variant and not a
    re-spelling of the exact framed program.

  `BandedFrame.toy_scale_only_the_frame_certifies` proves those two FAIL to intersect at the toy
  register (`N = 15`, `m = 8`): every certifying band there is `≥ 17 ≥ k`, which is the COINCIDENCE
  regime `k ≤ c` where `bandedFrameStages … c = frameStages …`.  So `…_discharged_at_15` is a
  certificate for the exact program.  This file supplies the regime where the two DO intersect.

  ## §0.A  ⚠ THE FINDING OF THIS ROUND — `L = 2048` AND `m = 4096` CANNOT CO-OCCUR

  `BandedC.min_certifying_band_RSA`, `BandedC.bandedC_certified_at_RSA2048` and
  `BandedFrame.rsa_scale_proper_but_not_discharged` all pair phase register `m = k+1 = 4096` with
  `L = Nat.log2 N = 2048`.  Those theorems are correct — `Nat.log2 N = 2048` is a HYPOTHESIS there
  and no algorithm-level hypothesis is present to contradict it.  But the moment one tries to feed
  such a band into the discharged bound, `BasicSettingRelaxed a r N (k+1) bits` enters, and it
  contains the QPE sizing `N² < 2^(k+1) ≤ 2N²`.  At `k + 1 = 4096` that forces

      2^4095 ≤ N² < 2^4096   ⇒   2^2047 ≤ N < 2^2048   ⇒   Nat.log2 N = 2047,   NOT 2048.

  `log2_2048_incompatible_with_phase_4096` (§5) proves the conjunction is CONTRADICTORY.  A capstone
  that assumed both would be VACUOUS — the exact failure mode this repo has shipped before.  §2's
  `log2_of_phase_register` computes the true value, `Nat.log2 N = k / 2`, from the sizing itself, so
  no capstone below can drift from it.

  ## §0.B  IS THE RSA THRESHOLD A THEOREM OR A `#guard`?  — A THEOREM.

  Checked by reading the Lean, not the docstrings:

  * `BandVacuity.threshold_sufficient` (`BandVacuity.lean:488`) — PROVED (`band_needed` +
    `four_pi_lt_235_kappa`, `nlinarith`).  It is the `235·m·L⁴ ≤ 2^c ⇒ 0 < certifiedBoundL L m c`
    direction, and it is what every positivity claim below rests on.
  * `BandVacuity.certified_at_L2048_m4096_c64` (`:643`) — PROVED, `threshold_sufficient` at
    `(2048, 4096, 64)` with the Nat inequality closed by `norm_num [thresholdNat]`.
  * `BandVacuity.not_certified_at_L2048_m4096_c63` (`:647`) — PROVED (`band_needed` + `nlinarith`
    against `kappa_lt`/`Real.pi_gt_d2`).
  * `BandVacuity.min_certifying_band_L2048_m4096` (`:659`) and its shift
    `BandedC.min_certifying_band_RSA` (`BandedC.lean:1068`) — PROVED, both halves.

  The `#guard`s at `BandVacuity.lean:594-596` and `BandedC.lean:1055-1056` are corroboration by the
  compiled evaluator only; **nothing below uses them**, and nothing below needs to: the positivity of
  every band this file certifies is `BandedC.bandedC_positive_of_threshold`, a theorem, applied to a
  `norm_num`-checked Nat inequality.

  ⚠ What is *not* a theorem anywhere: `BandVacuity.litBand` (the Coppersmith/Barenco `log₂ m + 3`
  band) is a TRANSCRIBED number, and `BandVacuity`'s own header says so.  This file never uses it.

  ## §0.C  WHAT IS BUILT

      §2  log2_eq_of_bounds / two_pow_le_of_sq / lt_two_pow_of_sq / log2_of_phase_register
          log2_of_basicRelaxed / log2_of_basicRelaxed_phase   -- ★ log₂ N is DETERMINED by the sizing
      §3  ProperCertifying L k c   -- the arithmetic side condition, and its five consequences
      §4  bandedFrame_proper_positive_certificate            -- ★★★★★ THE PARAMETRIC CAPSTONE
      §5  properCertifying_at_RSA / rsa_phase_register_forces_log2_2047
          log2_2048_incompatible_with_phase_4096 / rsa_band_proper_and_positive
          bandedFrame_certificate_at_RSA                     -- ★ the RSA instance
      §5.1 order_pred / rsaN / rsa_hypotheses_jointly_satisfiable
          bandedFrame_certificate_at_RSA_witness             -- ★ RSA register, HYPOTHESIS-FREE
      §6  the CONCRETE witness at `N = 16385 = 5·29·113` — hypothesis-FREE, band PROPER, GOOD base
      §7  the non-vacuity ledger

  ## §0.D  HONEST SCOPE

  * The three algorithm-level hypotheses (`BasicSettingRelaxed`, `2N ≤ 2^bits`, `a·ainv % N = 1`)
    stay hypotheses at RSA scale for any base of UNKNOWN order — `BasicSettingRelaxed` contains
    `Order a r N`, and exhibiting it for such a base is exactly as hard as the problem the algorithm
    solves.  §5 therefore proves the ARITHMETIC half (band proper, gap positive, `log₂ N` pinned)
    hypothesis-free and leaves those three named.  §5.1 then shows the set is nevertheless
    SATISFIABLE at the RSA register, with the honest caveat that the witness it uses (`a = N − 1`,
    `r = 2`) is a base that yields no factor.
  * §6 does what §5 cannot: at the SMALLEST scale where the proper and certifying regimes intersect
    it discharges *everything*.  `N = 16385 = 5·29·113` is odd and composite, `a = 3956` has order
    `4`, and `a^(r/2) = 2261` is neither `1` nor `−1` mod `N`, so the base is a GOOD one (565 = 5·113
    divides `a^(r/2) − 1` and `N`) — the witness is not a degenerate `a = N − 1` order-2 dodge.
  * Everything inherits `FrameIdealDischarge`'s object change: the certified functional is
    `probSuccessOfState` of `revState (…)`, the READOUT-FRAME-CORRECTED state.  Nothing here
    discharges `BandedFrame.IdealFramedRotationAchieves`, whose spelling omits that reversal;
    `FrameIdealDischarge.discharged_predicate_is_the_revState_one` keeps the difference on record.
  * No `sorry`, no `axiom`, no `native_decide`; no `by decide` in any parameter-binding theorem.
-/
import FormalRV.Descent.FrameIdealDischarge
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.BandedFrameRSA

open FormalRV.PauliRotation FormalRV.PPM.Prog FormalRV.Framework
open FormalRV.Descent FormalRV.Descent.StageParametric
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.PPMProgN
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.BandedC (bandedCRots bandedCEps bandedCBound)
open FormalRV.Descent.BandedFrame (bandedFrameStages bandedFrameProgN)
open FormalRV.Descent.FrameViaStages (frameStages)
open FormalRV.Descent.FrameIdealDischarge (bandedOutRev famInitCol)
open FormalRV.Descent.PPMSuccessFam (famWidth)
open FormalRV.Descent.StateTransfer (probSuccessOfState)
open FormalRV.Descent.BandVacuity (thresholdNat)
open FormalRV.BQAlgo (BasicSettingRelaxed)
open FormalRV.SQIRPort (κ Order)

/-! ## §2. ★★★ `log₂ N` IS NOT FREE — THE QPE SIZING DETERMINES IT.

`BasicSettingRelaxed a r N m bits` contains `N² < 2^m ≤ 2N²`.  That pins `N` to a HALF-OCTAVE, and
therefore pins `Nat.log2 N` exactly.  Nothing in the repo had said so, and §0.A is the price that was
being paid for not saying it.  These four lemmas are the only genuinely new analysis in this file;
everything from §3 on is instantiation. -/

/-- `Nat.log2` from a two-sided power bound.  `Nat.le_log2` / `Nat.log2_lt` (core), packaged. -/
theorem log2_eq_of_bounds (N L : Nat) (hN : 0 < N) (hlo : 2 ^ L ≤ N) (hhi : N < 2 ^ (L + 1)) :
    Nat.log2 N = L := by
  have h1 : L ≤ Nat.log2 N := (Nat.le_log2 (by omega)).mpr hlo
  have h2 : Nat.log2 N < L + 1 := (Nat.log2_lt (by omega)).mpr hhi
  omega

/-- The LOWER half of the sizing: `2^m ≤ 2N²` with `2L + 1 ≤ m` forces `2^L ≤ N`.  (If `N < 2^L`
then `2N² < 2·2^(2L) = 2^(2L+1) ≤ 2^m ≤ 2N²`.) -/
theorem two_pow_le_of_sq (N L m : Nat) (hm : 2 * L + 1 ≤ m) (h2 : 2 ^ m ≤ 2 * N ^ 2) :
    2 ^ L ≤ N := by
  by_contra hcon
  have hlt : N < 2 ^ L := by omega
  have hsq : N ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
  have hpe : ((2 : Nat) ^ L) ^ 2 = 2 ^ (2 * L) := by
    rw [← pow_mul]; congr 1; omega
  have hmono : (2 : Nat) ^ (2 * L + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hsucc : (2 : Nat) ^ (2 * L + 1) = 2 * 2 ^ (2 * L) := by rw [pow_succ]; ring
  omega

/-- The UPPER half: `N² < 2^m` with `m ≤ 2L + 2` forces `N < 2^(L+1)`. -/
theorem lt_two_pow_of_sq (N L m : Nat) (hm : m ≤ 2 * L + 2) (h1 : N ^ 2 < 2 ^ m) :
    N < 2 ^ (L + 1) := by
  by_contra hcon
  have hge : 2 ^ (L + 1) ≤ N := by omega
  have hsq : ((2 : Nat) ^ (L + 1)) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hge 2
  have hpe : ((2 : Nat) ^ (L + 1)) ^ 2 = 2 ^ (2 * L + 2) := by
    rw [← pow_mul]; congr 1; omega
  have hmono : (2 : Nat) ^ m ≤ 2 ^ (2 * L + 2) := Nat.pow_le_pow_right (by norm_num) hm
  omega

/-- **★★★ THE PHASE REGISTER DETERMINES `log₂ N`.**  A QPE register sized `N² < 2^m ≤ 2N²` with
`2L + 1 ≤ m ≤ 2L + 2` forces `Nat.log2 N = L` — both halves of the sizing are used, and each is
necessary (the upper bound alone allows smaller `N`, the lower alone allows larger). -/
theorem log2_of_phase_register (N L m : Nat) (hN : 0 < N)
    (hlo : 2 * L + 1 ≤ m) (hhi : m ≤ 2 * L + 2)
    (h1 : N ^ 2 < 2 ^ m) (h2 : 2 ^ m ≤ 2 * N ^ 2) : Nat.log2 N = L :=
  log2_eq_of_bounds N L hN (two_pow_le_of_sq N L m hlo h2) (lt_two_pow_of_sq N L m hhi h1)

/-- **★★★★ …SO `BasicSettingRelaxed` ALREADY FIXES `log₂ N`: it is `(m − 1) / 2`.**  No freedom is
left for a capstone to choose it.  (At the repo's toy witness `m = 8` this gives `Nat.log2 15 = 3`,
matching `BandVacuity.log2_15`; at `m = 4096` it gives `2047`, NOT the `2048` §0.A warns about.) -/
theorem log2_of_basicRelaxed {a r N m bits : Nat} (h : BasicSettingRelaxed a r N m bits)
    (hm : 1 ≤ m) : Nat.log2 N = (m - 1) / 2 := by
  obtain ⟨⟨ha_pos, ha_lt⟩, -, ⟨h1, h2⟩, -⟩ := h
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le a) ha_lt
  exact log2_of_phase_register N ((m - 1) / 2) m hN (by omega) (by omega) h1 h2

/-- …in the `m = k + 1` spelling every `Descent` capstone uses. -/
theorem log2_of_basicRelaxed_phase {a r N k bits : Nat}
    (h : BasicSettingRelaxed a r N (k + 1) bits) : Nat.log2 N = k / 2 := by
  have hx := log2_of_basicRelaxed h (by omega)
  rwa [Nat.add_sub_cancel] at hx

/-- The `L` a `BasicSettingRelaxed` register admits is exactly the one §3's `reg_lo`/`reg_hi` name.
Stated so the side condition can be checked against a candidate `L` without unfolding. -/
theorem log2_of_basicRelaxed_at {a r N k bits L : Nat}
    (h : BasicSettingRelaxed a r N (k + 1) bits)
    (hlo : 2 * L + 1 ≤ k + 1) (hhi : k + 1 ≤ 2 * L + 2) : Nat.log2 N = L := by
  obtain ⟨⟨ha_pos, ha_lt⟩, -, ⟨h1, h2⟩, -⟩ := h
  exact log2_of_phase_register N L (k + 1) (lt_of_le_of_lt (Nat.zero_le a) ha_lt) hlo hhi h1 h2

/-! ## §3. THE ARITHMETIC SIDE CONDITION — POSITIVE *and* PROPER, in one predicate.

Six Nat inequalities.  `reg_lo`/`reg_hi` are what tie the band's `L` to the algorithm's phase
register, and they are the reason §0.A cannot happen here: a `ProperCertifying 2048 4095 c` is
simply not constructible, because `2·2048 + 1 = 4097 > 4096`. -/

/-- **THE BAND IS POSITIVE AND PROPER.**  `L` is the modulus scale (`log₂ N`), `k + 1` the phase
register, `c` the band.

* `band_ge_two` / `proper` — the object is a genuine variant of the exact ladder;
* `reg_lo` / `reg_hi` — `k + 1` is a QPE register for a modulus of scale `L` (§2);
* `threshold` — `BandVacuity.thresholdNat`'s decidable sufficient condition for positivity. -/
structure ProperCertifying (L k c : Nat) : Prop where
  /-- The band is at least `2`, so `BandedC.bandedCRots_escapes_RAngle` applies. -/
  band_ge_two : 2 ≤ c
  /-- The band is PROPER — strictly inside the register, so the ladder is not the exact one. -/
  proper : c + 2 ≤ k + 1
  /-- The modulus is at least `2`, so `κ/L⁴` is defined and finite. -/
  one_le_L : 1 ≤ L
  /-- The phase register is a QPE register for scale `L` (lower half). -/
  reg_lo : 2 * L + 1 ≤ k + 1
  /-- …and the upper half. -/
  reg_hi : k + 1 ≤ 2 * L + 2
  /-- `235·(k+1)·L⁴ ≤ 2^(c+1)` — `BandVacuity.threshold_sufficient`, shifted by `BandedC`. -/
  threshold : thresholdNat (k + 1) L ≤ 2 ^ (c + 1)

namespace ProperCertifying

variable {L k c : Nat}

/-- **THE GAP IS POSITIVE** — `BandedC.bandedC_positive_of_threshold`, a theorem, applied. -/
theorem bound_pos (h : ProperCertifying L k c) : 0 < bandedCBound L (k + 1) c :=
  FormalRV.Descent.BandedC.bandedC_positive_of_threshold L (k + 1) c h.one_le_L (by omega)
    h.threshold

/-- …in the `κ − 2ε` spelling `FrameIdealDischarge` states its bound in. -/
theorem gap_pos (h : ProperCertifying L k c) :
    0 < κ / (L : ℝ) ^ 4 - 2 * bandedCEps (k + 1) c := by
  have hx := h.bound_pos
  rwa [FormalRV.Descent.BandedC.bandedCBound_eq] at hx

/-- **THE BAND IS NOT THE COINCIDENCE BAND.**  `BandedFrame.discharge_band_excludes_properness`
is the converse; this is the direction the capstone needs. -/
theorem not_coincidence (h : ProperCertifying L k c) : ¬ (k ≤ c) := by
  have := h.proper; omega

/-- **THE STAGE-3 LIST IS NOT THE EXACT LADDER** — `BandedC.bandedCRots_ne_exact`, reused. -/
theorem variant (h : ProperCertifying L k c) :
    bandedCRots (k + 1) c ≠ exactIQFTRots (k + 1) :=
  FormalRV.Descent.BandedC.bandedCRots_ne_exact k c (by have := h.band_ge_two; omega) h.proper

/-- **…AND THE WHOLE STAGE SPEC DIFFERS**, not merely its stage-3 list: `bandedFrameStages` and
`frameStages` are `qpeStages` at the SAME `(k, k+1, anc, framedOracleGate)` and differ exactly in
the `meas` field, so `variant` separates the two `StageSpec`s themselves. -/
theorem stages_ne (h : ProperCertifying L k c) (bits N a ainv anc : Nat) :
    bandedFrameStages k bits N a ainv anc c ≠ frameStages k bits N a ainv anc := by
  intro hEq
  exact h.variant (congrArg StageSpec.meas hEq)

/-- **THE BAND ESCAPES `RAngle`** — `BandedC.bandedCRots_escapes_RAngle`, reused. -/
theorem escapes_RAngle (h : ProperCertifying L k c) :
    ∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (c + 2) :=
  (FormalRV.Descent.BandedC.bandedCRots_escapes_RAngle (k + 1) c h.band_ge_two
    (by have := h.proper; omega)).2.2

end ProperCertifying

/-! ## §4. ★★★★★ THE PARAMETRIC CAPSTONE.

Three algorithm-level hypotheses (`FixedBridgeProof.frameSuccessProb_ge_kappa_minimal`'s, unchanged)
plus one arithmetic bundle.  **No ideal-side hypothesis** — that is `FrameIdealDischarge`'s
contribution, and it is what separates this from `BandedFrame.bandedFrame_variant_capstone`, whose
conjunct 8 rests on the unwitnessed `IdealFramedRotationAchieves`. -/

/-- **★★★★★ A GENUINE BANDED VARIANT OF THE FRAMED SHOR PROGRAM, WITH A STRICTLY POSITIVE
CERTIFIED SUCCESS PROBABILITY AND NO UNWITNESSED HYPOTHESIS.**

On `(h_basic_r, hN2, h_inv)` — the three `FixedBridgeProof.frameSuccessProb_ge_kappa_minimal`
carries — and `hband : ProperCertifying L k c`:

1. **CERTIFIED** — the band-`c` framed program's own success probability is at least
   `bandedCBound (log₂ N) (k+1) c = κ/(log₂ N)⁴ − 2·bandedCEps (k+1) c`;
2. **POSITIVE** — that number is `> 0`…
3. …hence the success probability itself is `> 0`;
4. **`log₂ N` IS PINNED** by the register (§2) — it is `k / 2`, not a free parameter;
5. **PROPER** — `c + 2 ≤ k + 1`;
6. **NOT THE COINCIDENCE BAND** — `¬ (k ≤ c)`, so `BandedFrame`'s `bandedFrameStages = frameStages`
   collapse does not apply;
7. **A GENUINE VARIANT** — stage-3 list, and the whole stage spec, differ from the exact framed one;
8. **OUTSIDE `RAngle`** — the deepest kept rung's angle is denoted by no single `RAngle`;
9. **ANNOTATED** — `wf`, `wfN`, ledger vanishes above the band and is positive AT the band.

⚠ The certified functional is `probSuccessOfState` of `bandedOutRev`, i.e. of the READOUT-FRAME
REVERSED state (`FrameIdealDischarge` §1).  See §0.D. -/
theorem bandedFrame_proper_positive_certificate (a ainv r N bits k anc c L : Nat)
    (h_basic_r : BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1)
    (hband : ProperCertifying L k c) :
    probSuccessOfState a r N (k + 1)
          (bandedOutRev k bits N a ainv anc c (famInitCol k bits N a ainv))
        ≥ bandedCBound L (k + 1) c
      ∧ 0 < bandedCBound L (k + 1) c
      ∧ 0 < probSuccessOfState a r N (k + 1)
          (bandedOutRev k bits N a ainv anc c (famInitCol k bits N a ainv))
      ∧ Nat.log2 N = L
      ∧ c + 2 ≤ k + 1
      ∧ ¬ (k ≤ c)
      ∧ bandedCRots (k + 1) c ≠ exactIQFTRots (k + 1)
      ∧ bandedFrameStages k bits N a ainv anc c ≠ frameStages k bits N a ainv anc
      ∧ (∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (c + 2))
      ∧ PPMProg.wf ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv))
          = true
      ∧ PPMProgN.wfN (bandedFrameProgN k bits N a ainv anc c) = true
      ∧ (∀ d, c + 3 ≤ d → countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c) = 0)
      ∧ 0 < countMagicN ⟨c + 2⟩ (bandedFrameProgN k bits N a ainv anc c) := by
  obtain ⟨hN_pos, hN, hbits, h_sizing⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  have hlog : Nat.log2 N = L := log2_of_basicRelaxed_at h_basic_r hband.reg_lo hband.reg_hi
  have hcert := FormalRV.Descent.FrameIdealDischarge.bandedFrame_success_ge_discharged
    a ainv r N bits k anc c hbits hN_pos hN hN2 h_basic_r h_sizing h_inv
  rw [hlog] at hcert
  have hgap : 0 < κ / (L : ℝ) ^ 4 - 2 * bandedCEps (k + 1) c := hband.gap_pos
  refine ⟨?_, hband.bound_pos, lt_of_lt_of_le hgap hcert, hlog, hband.proper,
    hband.not_coincidence, hband.variant, hband.stages_ne bits N a ainv anc, hband.escapes_RAngle,
    FormalRV.Descent.BandedFrame.bandedFrameStages_wf k bits N a ainv anc c hbits hN_pos hN hN2,
    FormalRV.Descent.BandedFrame.wfN_bandedFrameProgN k bits N a ainv anc c hbits hN_pos hN hN2,
    fun d hd => FormalRV.Descent.BandedFrame.bandedFrame_ledger_vanishes_above_band
      k bits N a ainv anc c d (by have := hband.band_ge_two; omega) hd,
    FormalRV.Descent.BandedFrame.bandedFrame_ledger_nonzero_at_band k bits N a ainv anc c
      (by have := hband.band_ge_two; omega) (by have := hband.proper; omega)⟩
  rw [FormalRV.Descent.BandedC.bandedCBound_eq]
  exact hcert

/-! ## §5. THE RSA-2048 INSTANCE — the arithmetic, hypothesis-free; the algorithm side, named. -/

/-- **★★★ THE RSA-SCALE ARITHMETIC, HYPOTHESIS-FREE — AT THE CORRECTED SCALE `L = 2047`.**
Phase register `k + 1 = 4096`, band `c = 63`.  `thresholdNat 4096 2047 = 16900485504880783360 ≤ 2^64`,
`63 + 2 = 65 ≤ 4096`, and `2·2047 + 1 = 4095 ≤ 4096 ≤ 4096 = 2·2047 + 2`.

⚠ Compare `BandedC.min_certifying_band_RSA`, which is at `L = 2048`: that scale is UNREACHABLE from
a 4096-wire QPE register (§0.A, `log2_2048_incompatible_with_phase_4096`).  The threshold is
slightly EASIER at `2047` (`1.690e19` against `1.693e19`), so band `63` still certifies. -/
theorem properCertifying_at_RSA : ProperCertifying 2047 4095 63 where
  band_ge_two := by norm_num
  proper := by norm_num
  one_le_L := by norm_num
  reg_lo := by norm_num
  reg_hi := by norm_num
  threshold := by norm_num [thresholdNat]

/-- **★★★ THE 4096-WIRE PHASE REGISTER PINS `log₂ N` TO 2047.**  §2 at `m = 4096`. -/
theorem rsa_phase_register_forces_log2_2047 {a r N bits : Nat}
    (h : BasicSettingRelaxed a r N (4095 + 1) bits) : Nat.log2 N = 2047 :=
  log2_of_basicRelaxed_at h (by norm_num) (by norm_num)

/-- **★★★★ §0.A AS A THEOREM — `log₂ N = 2048` AND A 4096-WIRE QPE REGISTER ARE CONTRADICTORY.**
So a capstone conjoining `BasicSettingRelaxed a r N 4096 bits` with `BandedC`'s / `BandedFrame`'s
`Nat.log2 N = 2048` RSA hypothesis would be VACUOUS.  Recorded as a theorem so it cannot be lost. -/
theorem log2_2048_incompatible_with_phase_4096 {a r N bits : Nat}
    (h : BasicSettingRelaxed a r N (4095 + 1) bits) (hL : Nat.log2 N = 2048) : False := by
  have := rsa_phase_register_forces_log2_2047 h
  omega

/-- **★★★ THE RSA BAND IS SIMULTANEOUSLY POSITIVE, PROPER, AND NOT THE COINCIDENCE BAND.**  The
corrected companion to `BandedFrame.rsa_scale_proper_but_not_discharged` (which is stated at the
unreachable `L = 2048`): every conjunct here is at the scale a 4096-wire register actually has. -/
theorem rsa_band_proper_and_positive :
    0 < bandedCBound 2047 4096 63
      ∧ 0 < κ / (2047 : ℝ) ^ 4 - 2 * bandedCEps 4096 63
      ∧ 63 + 2 ≤ 4095 + 1
      ∧ ¬ (4095 ≤ 63)
      ∧ bandedCRots 4096 63 ≠ exactIQFTRots 4096
      ∧ (∀ α : RAngle, α.val ≠ Real.pi / 2 ^ 65) :=
  ⟨properCertifying_at_RSA.bound_pos, properCertifying_at_RSA.gap_pos, by norm_num, by norm_num,
   properCertifying_at_RSA.variant, properCertifying_at_RSA.escapes_RAngle⟩

/-- **★★★★ THE RSA-2048 CERTIFICATE.**  Everything arithmetic is discharged; the three algorithm
hypotheses remain, and §0.D says why they must (`BasicSettingRelaxed` contains `Order a r N` for a
2048-bit modulus).

This is a POSITIVE lower bound at a PROPER band: the ladder is 65 rungs deep instead of 4097, it is
provably not the exact ladder, `¬ (4095 ≤ 63)` so it is not the coincidence band, and the certified
success probability is strictly greater than zero. -/
theorem bandedFrame_certificate_at_RSA (a ainv r N bits anc : Nat)
    (h_basic_r : BasicSettingRelaxed a r N (4095 + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    probSuccessOfState a r N (4095 + 1)
          (bandedOutRev 4095 bits N a ainv anc 63 (famInitCol 4095 bits N a ainv))
        ≥ bandedCBound 2047 4096 63
      ∧ 0 < bandedCBound 2047 4096 63
      ∧ 0 < probSuccessOfState a r N (4095 + 1)
          (bandedOutRev 4095 bits N a ainv anc 63 (famInitCol 4095 bits N a ainv))
      ∧ Nat.log2 N = 2047
      ∧ 63 + 2 ≤ 4095 + 1
      ∧ ¬ (4095 ≤ 63)
      ∧ bandedCRots 4096 63 ≠ exactIQFTRots 4096
      ∧ bandedFrameStages 4095 bits N a ainv anc 63 ≠ frameStages 4095 bits N a ainv anc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, -, -⟩ :=
    bandedFrame_proper_positive_certificate a ainv r N bits 4095 anc 63 2047
      h_basic_r hN2 h_inv properCertifying_at_RSA
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### §5.1 ⚠ THE RSA HYPOTHESIS SET IS SATISFIABLE — a JOINT WITNESS at the 4096-wire register.

`#verify_clean` cannot see vacuity, and §5 would be worthless if `BasicSettingRelaxed a r N 4096 bits`
were unsatisfiable — which, after §0.A, is a live worry rather than a formality.  It is not: the
whole hypothesis set is discharged below at `N = 2^2048 − 1`, a genuine 2048-bit odd composite
(`3 ∣ N`, since `N = 4^1024 − 1`), whose square lands exactly in the half-octave a 4096-wire QPE
register wants.

⚠ **WHAT THIS WITNESS IS AND IS NOT.**  It witnesses SATISFIABILITY of §5's hypotheses at the RSA
register, nothing more.  Its base is `a = N − 1` with order `r = 2`, i.e. `a^(r/2) ≡ −1`: the order
is genuine and the QPE bound genuinely applies, but this particular base yields no factor of `N`
through Shor's classical post-processing.  Exhibiting a base of unknown order at a 2048-bit modulus
is exactly as hard as the problem the algorithm solves — that is §0.D's point, and this witness does
not evade it.  §6's `N = 16385` witness is the one with a GOOD base. -/

/-- `(N−1)² ≡ 1 (mod N)` — the classical square root of unity.  Parametric; no `decide`. -/
theorem pred_sq_mod (N : Nat) (hN : 3 ≤ N) : (N - 1) ^ 2 % N = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
  have h : (M + 3 - 1) ^ 2 = 1 + (M + 3) * (M + 1) := by
    have hm : M + 3 - 1 = M + 2 := by omega
    rw [hm]; ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- …in the `a · ainv % N = 1` spelling every `Descent` capstone takes. -/
theorem pred_mul_pred_mod (N : Nat) (hN : 3 ≤ N) : (N - 1) * (N - 1) % N = 1 := by
  have hx := pred_sq_mod N hN
  rwa [pow_two] at hx

/-- **★★ `N − 1` HAS ORDER EXACTLY `2` MODULO `N`, AT EVERY `N ≥ 3`.**  Reusable: this is the one
`SQIRPort.Order` witness that needs no computation at all, so it is available at any scale — which
is precisely what an RSA-scale satisfiability check needs. -/
theorem order_pred (N : Nat) (hN : 3 ≤ N) : Order (N - 1) 2 N := by
  refine ⟨by norm_num, pred_sq_mod N hN, ?_⟩
  intro s hs hsr
  interval_cases s
  rw [pow_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `X² ≤ 2·(X−1)²` for `X ≥ 4` — the arithmetic that puts `(2^L − 1)²` above `2^(2L−1)`. -/
theorem sq_le_two_mul_pred_sq (X : Nat) (hX : 4 ≤ X) : X ^ 2 ≤ 2 * (X - 1) ^ 2 := by
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- The witness modulus: `2^2048 − 1`, a 2048-bit odd composite. -/
def rsaN : Nat := 2 ^ 2048 - 1

theorem rsa_four_le : (4 : Nat) ≤ 2 ^ 2048 := by
  calc (4 : Nat) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 2048 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

theorem rsaN_ge_three : 3 ≤ rsaN := by
  have := rsa_four_le; unfold rsaN; omega

theorem rsaN_odd : rsaN % 2 = 1 := by
  have h : (2 : Nat) ^ 2048 = 2 * 2 ^ 2047 := by rw [← pow_succ']
  have h4 := rsa_four_le
  unfold rsaN; omega

/-- `N = 4^1024 − 1`, so `3 ∣ N`: the witness modulus is COMPOSITE, not a prime or a power of two.
(`Nat.sub_dvd_pow_sub_pow`, reused — nothing is evaluated.) -/
theorem rsaN_composite : 3 ∣ rsaN := by
  have h : (4 : Nat) ^ 1024 = 2 ^ 2048 := by
    rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
  have hd := Nat.sub_dvd_pow_sub_pow 4 1 1024
  rw [one_pow, h, show (4 : Nat) - 1 = 3 from rfl] at hd
  exact hd

theorem rsaN_sq_lt : rsaN ^ 2 < 2 ^ (4095 + 1) := by
  have h4 := rsa_four_le
  have h1 : rsaN < 2 ^ 2048 := by unfold rsaN; omega
  calc rsaN ^ 2 < ((2 : Nat) ^ 2048) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    _ = 2 ^ (4095 + 1) := by rw [← pow_mul]

theorem rsaN_sq_ge : 2 ^ (4095 + 1) ≤ 2 * rsaN ^ 2 := by
  have h := sq_le_two_mul_pred_sq (2 ^ 2048) rsa_four_le
  have he : ((2 : Nat) ^ 2048) ^ 2 = 2 ^ (4095 + 1) := by rw [← pow_mul]
  unfold rsaN; omega

theorem rsaN_lt_pow : rsaN < 2 ^ 2049 := by
  have h : (2 : Nat) ^ 2049 = 2 * 2 ^ 2048 := by rw [← pow_succ']
  have h4 := rsa_four_le
  unfold rsaN; omega

theorem rsa_witness_hN2 : 2 * rsaN ≤ 2 ^ 2049 := by
  have h : (2 : Nat) ^ 2049 = 2 * 2 ^ 2048 := by rw [← pow_succ']
  have h4 := rsa_four_le
  unfold rsaN; omega

theorem rsa_witness_inv : (rsaN - 1) * (rsaN - 1) % rsaN = 1 :=
  pred_mul_pred_mod rsaN rsaN_ge_three

/-- **★★★ THE 4096-WIRE QPE SETTING IS SATISFIABLE.**  `rsaN² ∈ [2^4095, 2^4096)` exactly, so the
register `k + 1 = 4096` is the right one for this modulus — the sizing is not slack. -/
theorem rsa_witness_basic : BasicSettingRelaxed (rsaN - 1) 2 rsaN (4095 + 1) 2049 :=
  ⟨⟨by have := rsaN_ge_three; omega, by have := rsaN_ge_three; omega⟩,
   order_pred rsaN rsaN_ge_three, ⟨rsaN_sq_lt, rsaN_sq_ge⟩, rsaN_lt_pow⟩

/-- …and §2 then reads `log₂ rsaN = 2047` off the SAME sizing, confirming §0.A at the witness. -/
theorem rsa_witness_log2 : Nat.log2 rsaN = 2047 :=
  rsa_phase_register_forces_log2_2047 rsa_witness_basic

/-- **★★★★ §5's HYPOTHESIS SET, JOINTLY SATISFIED AT THE RSA REGISTER.**  Every hypothesis of
`bandedFrame_certificate_at_RSA` holds at `(a, ainv, r, N, bits) = (rsaN−1, rsaN−1, 2, rsaN, 2049)`,
at a modulus that is 2048 bits, odd, and composite; and the band 63 is proper and not the
coincidence band.  So §5 is not vacuous.  ⚠ See §5.1's header for what this witness does NOT show. -/
theorem rsa_hypotheses_jointly_satisfiable :
    BasicSettingRelaxed (rsaN - 1) 2 rsaN (4095 + 1) 2049
      ∧ 2 * rsaN ≤ 2 ^ 2049
      ∧ (rsaN - 1) * (rsaN - 1) % rsaN = 1
      ∧ ProperCertifying 2047 4095 63
      ∧ Nat.log2 rsaN = 2047
      ∧ rsaN % 2 = 1
      ∧ 3 ∣ rsaN
      ∧ 3 ≤ rsaN
      ∧ 63 + 2 ≤ 4095 + 1
      ∧ ¬ (4095 ≤ 63) :=
  ⟨rsa_witness_basic, rsa_witness_hN2, rsa_witness_inv, properCertifying_at_RSA,
   rsa_witness_log2, rsaN_odd, rsaN_composite, rsaN_ge_three, by norm_num, by norm_num⟩

/-- **★★★★★ THE RSA-REGISTER CERTIFICATE, HYPOTHESIS-FREE.**  §5's capstone at §5.1's witness: a
PROPER band-63 variant of the framed Shor program, on a 4096-wire phase register over a 2048-bit odd
composite modulus, with a STRICTLY POSITIVE certified success probability and no hypothesis at all.

⚠ This is a statement about the QPE/band chain, not a factoring claim: §5.1's base has order 2. -/
theorem bandedFrame_certificate_at_RSA_witness (anc : Nat) :
    probSuccessOfState (rsaN - 1) 2 rsaN (4095 + 1)
          (bandedOutRev 4095 2049 rsaN (rsaN - 1) (rsaN - 1) anc 63
            (famInitCol 4095 2049 rsaN (rsaN - 1) (rsaN - 1)))
        ≥ bandedCBound 2047 4096 63
      ∧ 0 < bandedCBound 2047 4096 63
      ∧ 0 < probSuccessOfState (rsaN - 1) 2 rsaN (4095 + 1)
          (bandedOutRev 4095 2049 rsaN (rsaN - 1) (rsaN - 1) anc 63
            (famInitCol 4095 2049 rsaN (rsaN - 1) (rsaN - 1)))
      ∧ Nat.log2 rsaN = 2047
      ∧ 63 + 2 ≤ 4095 + 1
      ∧ ¬ (4095 ≤ 63)
      ∧ bandedCRots 4096 63 ≠ exactIQFTRots 4096
      ∧ bandedFrameStages 4095 2049 rsaN (rsaN - 1) (rsaN - 1) anc 63
          ≠ frameStages 4095 2049 rsaN (rsaN - 1) (rsaN - 1) anc :=
  bandedFrame_certificate_at_RSA (rsaN - 1) (rsaN - 1) 2 rsaN 2049 anc
    rsa_witness_basic rsa_witness_hN2 rsa_witness_inv

/-! ## §6. ★★★★★ THE HYPOTHESIS-FREE WITNESS — `N = 16385 = 5 · 29 · 113`.

§5 cannot discharge `BasicSettingRelaxed` at RSA scale, and saying so is not enough: an
unsatisfiable hypothesis set would make §4 worthless and `#verify_clean` cannot see that.  So the
whole hypothesis set is discharged HERE, at the smallest scale where the certifying and proper
regimes intersect.

**Why the toy scale does not work and this one does.**  A proper certifying band needs
`235·(k+1)·L⁴ ≤ 2^(c+1)` with `c + 2 ≤ k + 1` and `k + 1 ≈ 2L + 2`, i.e. roughly
`235·(2L+2)·L⁴ ≤ 2^(2L+1)`.  At `L = 3` (`N = 15`) that is `152280 ≤ 128` — false by four orders of
magnitude, which is `BandedFrame.toy_scale_only_the_frame_certifies`.  It first becomes true at
`L = 14`: `235·29·14⁴ = 261805040 ≤ 2^28 = 268435456`, with barely 2.5% of room.

**The witness.**  `N = 16385 = 5·29·113` (odd, composite), `a = 3956`, `r = 4`, `ainv = 14691`,
`bits = 16`, `k = 28` (so the phase register is `29` wires), band `c = 27`.
`a² ≡ 2261 (mod N)` is neither `1` nor `N − 1 = 16384`, and `565 = 5·113` divides both `2260` and
`N`, so `a` is a GOOD base — the witness is not an `a = N − 1` order-2 degeneracy. -/

/-- `a = 3956` has multiplicative order `4` mod `16385`.  Modelled on
`Shor.ProgramAdapters.witness15_order`: the `∀`-minimality clause is `interval_cases`, not `decide`
(there is no `Decidable` instance for an unbounded `∀ s : Nat`). -/
theorem witness16385_order : Order 3956 4 16385 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro s hs hsr
  interval_cases s <;> norm_num

/-- The full Shor setting at the witness: `N² = 268468225 < 2^29 = 536870912 ≤ 536936450 = 2N²`. -/
theorem witness16385_basic : BasicSettingRelaxed 3956 4 16385 (28 + 1) 16 :=
  ⟨⟨by norm_num, by norm_num⟩, witness16385_order, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem witness16385_hN2 : 2 * 16385 ≤ 2 ^ 16 := by norm_num

theorem witness16385_inv : 3956 * 14691 % 16385 = 1 := by norm_num

/-- `Nat.log2 16385 = 14`, DERIVED from the register sizing rather than computed — so it is the same
fact §4 uses, not a coincidence. -/
theorem witness16385_log2 : Nat.log2 16385 = 14 :=
  log2_of_basicRelaxed_at witness16385_basic (by norm_num) (by norm_num)

/-- **THE BAND AT THE WITNESS IS POSITIVE AND PROPER.**  `thresholdNat 29 14 = 261805040 ≤ 2^28`,
and `27 + 2 = 29 ≤ 29`: the ladder is 29 rungs deep against the exact ladder's 30. -/
theorem properCertifying_at_16385 : ProperCertifying 14 28 27 where
  band_ge_two := by norm_num
  proper := by norm_num
  one_le_L := by norm_num
  reg_lo := by norm_num
  reg_hi := by norm_num
  threshold := by norm_num [thresholdNat]

/-- **★★★★★ THE CERTIFICATE, WITH NO HYPOTHESIS OF ANY KIND.**  A genuinely BANDED variant of the
framed Shor program at an odd composite modulus, whose success probability is certified STRICTLY
POSITIVE, at a band that is PROPER (`27 + 2 ≤ 29`) and NOT the coincidence band (`¬ (28 ≤ 27)`).

This is the object the milestone asked for: positive **and** proper **and** hypothesis-free. -/
theorem bandedFrame_proper_positive_certificate_at_16385 (anc : Nat) :
    probSuccessOfState 3956 4 16385 (28 + 1)
          (bandedOutRev 28 16 16385 3956 14691 anc 27 (famInitCol 28 16 16385 3956 14691))
        ≥ bandedCBound 14 (28 + 1) 27
      ∧ 0 < bandedCBound 14 (28 + 1) 27
      ∧ 0 < probSuccessOfState 3956 4 16385 (28 + 1)
          (bandedOutRev 28 16 16385 3956 14691 anc 27 (famInitCol 28 16 16385 3956 14691))
      ∧ Nat.log2 16385 = 14
      ∧ 27 + 2 ≤ 28 + 1
      ∧ ¬ (28 ≤ 27)
      ∧ bandedCRots (28 + 1) 27 ≠ exactIQFTRots (28 + 1)
      ∧ bandedFrameStages 28 16 16385 3956 14691 anc 27
          ≠ frameStages 28 16 16385 3956 14691 anc
      ∧ (∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (27 + 2))
      ∧ PPMProg.wf ((bandedFrameStages 28 16 16385 3956 14691 anc 27).prog
          (famWidth 28 16 16385 3956 14691)) = true
      ∧ PPMProgN.wfN (bandedFrameProgN 28 16 16385 3956 14691 anc 27) = true
      ∧ (∀ d, 27 + 3 ≤ d → countMagicN ⟨d⟩ (bandedFrameProgN 28 16 16385 3956 14691 anc 27) = 0)
      ∧ 0 < countMagicN ⟨27 + 2⟩ (bandedFrameProgN 28 16 16385 3956 14691 anc 27) :=
  bandedFrame_proper_positive_certificate 3956 14691 4 16385 16 28 anc 27 14
    witness16385_basic witness16385_hN2 witness16385_inv properCertifying_at_16385

/-! ## §7. ⚠ NON-VACUITY, AND THE FREE-VARIABLE DEPENDENCY CHECK. -/

/-- **★★★★★ THE ANTI-VACUITY CERTIFICATE.**  Every hypothesis §4 takes, satisfied SIMULTANEOUSLY at
one concrete configuration, together with the two properties that say the theorem is not secretly
about the exact program:

* the band is PROPER (`27 + 2 ≤ 28 + 1`) — so `BandedC.bandedCRots_ne_exact` applies;
* the band is NOT the coincidence band (`¬ (28 ≤ 27)`) — so `BandedFrame`'s
  `bandedFrameStages … c = frameStages …` collapse does NOT apply;

and the two properties that say the witness is not degenerate:

* `N = 16385 = 5·29·113` is odd and composite — a real modulus, not `2^j` and not prime;
* `a = 3956` is a GOOD base: `r = 4` is even, `a^(r/2) % N = 2261 ∉ {1, N−1}`, and `565 = 5·113`
  divides both `a^(r/2) − 1` and `N`, so this base actually splits `N`.

⚠ `565 ∣ N ∧ 565 ∣ (a² % N − 1) ∧ 1 < 565 < N` is stated instead of a `Nat.gcd` value so that every
conjunct is a `norm_num` arithmetic fact and none rests on kernel-reducing a well-founded
recursion. -/
theorem hypotheses_jointly_satisfiable_and_band_proper :
    BasicSettingRelaxed 3956 4 16385 (28 + 1) 16
      ∧ 2 * 16385 ≤ 2 ^ 16
      ∧ 3956 * 14691 % 16385 = 1
      ∧ ProperCertifying 14 28 27
      ∧ 27 + 2 ≤ 28 + 1
      ∧ ¬ (28 ≤ 27)
      ∧ Nat.log2 16385 = 14
      ∧ 16385 = 5 * 29 * 113
      ∧ 16385 % 2 = 1
      ∧ 3956 ^ 2 % 16385 = 2261
      ∧ 2261 ≠ 1
      ∧ 2261 ≠ 16385 - 1
      ∧ (565 ∣ 16385 ∧ 565 ∣ (2261 - 1) ∧ 1 < 565 ∧ 565 < 16385)
      ∧ bandedCRots (28 + 1) 27 ≠ exactIQFTRots (28 + 1) :=
  ⟨witness16385_basic, witness16385_hN2, witness16385_inv, properCertifying_at_16385,
   by norm_num, by norm_num, witness16385_log2, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
   properCertifying_at_16385.variant⟩

/-- **⚠ `ProperCertifying` IS NOT UNINHABITED AT SCALE EITHER.**  Both the toy-adjacent witness and
the RSA-scale one, side by side, so the predicate cannot be read as satisfiable only at one point. -/
theorem properCertifying_inhabited_at_both_scales :
    ProperCertifying 14 28 27 ∧ ProperCertifying 2047 4095 63 :=
  ⟨properCertifying_at_16385, properCertifying_at_RSA⟩

/-- **⚠ …AND THE WITNESS BAND IS NOT CHERRY-PICKED FROM A WIDE RANGE — IT IS THE ONLY ONE.**  At the
`N = 16385` register, `ProperCertifying 14 28 c` holds for `c = 27` and for no other `c`: properness
caps `c` at `27`, and the threshold `261805040 ≤ 2^(c+1)` rules out every `c ≤ 26` (`2^27 =
134217728`).  So the certifying and proper regimes meet in a SINGLE point at this scale — which is
also why no smaller register works. -/
theorem properCertifying_at_16385_is_unique (c : Nat) (h : ProperCertifying 14 28 c) : c = 27 := by
  by_contra hne
  have hp := h.proper
  have ht := h.threshold
  have hmono : (2 : Nat) ^ (c + 1) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hthr : thresholdNat (28 + 1) 14 = 261805040 := by norm_num [thresholdNat]
  rw [hthr] at ht
  norm_num at hmono
  omega

/-- **⚠ …AND AT THE RSA REGISTER THE BAND CANNOT BE NARROWED BELOW 63.**  `thresholdNat 4096 2047 =
16900485504880783360 > 9223372036854775808 = 2^63`, so every `ProperCertifying 2047 4095 c` has
`c ≥ 63`.  (The proper cap there is `4094`, so unlike §6 the RSA regime is a wide interval — the
band-63 instance is its NARROWEST, i.e. cheapest, member.) -/
theorem properCertifying_at_RSA_band_is_minimal (c : Nat) (h : ProperCertifying 2047 4095 c) :
    63 ≤ c := by
  by_contra hne
  have ht := h.threshold
  have hmono : (2 : Nat) ^ (c + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hthr : thresholdNat (4095 + 1) 2047 = 16900485504880783360 := by norm_num [thresholdNat]
  rw [hthr] at ht
  norm_num at hmono
  omega

/-- **⚠ AND IT IS NOT VACUOUSLY TRUE OF EVERYTHING.**  At the repo's own toy register (`L = 3`,
`k = 7`, i.e. `N = 15` with 8 phase wires) NO band is proper and certifying: `c + 2 ≤ 8` forces
`c ≤ 6`, hence `2^(c+1) ≤ 128 < 152280 = thresholdNat 8 3`.  So `ProperCertifying 3 7 c` is
uninhabited for every `c` — which is exactly `BandedFrame.toy_scale_only_the_frame_certifies`,
re-derived from the side condition rather than from the bound. -/
theorem properCertifying_uninhabited_at_toy (c : Nat) (h : ProperCertifying 3 7 c) : False := by
  have hp := h.proper
  have ht := h.threshold
  have hc : c + 1 ≤ 7 := by omega
  have hmono : (2 : Nat) ^ (c + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hc
  have hthr : thresholdNat (7 + 1) 3 = 152280 := by norm_num [thresholdNat]
  rw [hthr] at ht
  norm_num at hmono
  omega

/-! ### §7.1 ⚠ THE FREE-VARIABLE DEPENDENCY CHECK — RUN, then deleted.  Verbatim outcomes.

Three perturbations of §4's conclusion were made in a scratch copy of this file, each leaving the
proof term untouched, to confirm that every parameter of the statement is load-bearing.  Verbatim
outcomes are recorded in the round report; the scratch copy is deleted.  The `anc` perturbation is
EXPECTED to survive — `StageParametric.StageSpec.rots` is `prep ++ (oracle ++ meas)` and `anc`
occurs only in stage 4 (`sweep`), so every rotation-program conjunct is `anc`-independent by
construction (`BandedFrame` §9 TEST 4 records the same structural fact). -/

/-- **⚠ THE BAND IS A REAL DIAL AT A `ProperCertifying` BAND, ON THE FRAMED OBJECT ITSELF.**  At
every band `ProperCertifying` admits, widening by ONE strictly changes both sides of the tradeoff:

* the band-`c` framed program's magic ledger at depth `c + 3` is ZERO and the band-`(c+1)` one's is
  POSITIVE — the two programs are demonstrably different objects, not the same one relabelled;
* and the certified number STRICTLY improves.

Both `h.proper` and `h.band_ge_two` are load-bearing here: the ledger is positive at depth `c + 3`
only because `c + 2 ≤ k + 1` puts that rung inside the register.  (`BandedC.bandedC_tradeoff_strict`
is the generic-object version; this is the same dial at `bandedFrameProgN`, which `BandedFrame` does
not state.) -/
theorem band_is_a_real_dial (k bits N a ainv anc c L : Nat) (h : ProperCertifying L k c) :
    countMagicN ⟨c + 3⟩ (bandedFrameProgN k bits N a ainv anc c) = 0
      ∧ 0 < countMagicN ⟨c + 3⟩ (bandedFrameProgN k bits N a ainv anc (c + 1))
      ∧ bandedCBound L (k + 1) c < bandedCBound L (k + 1) (c + 1) :=
  ⟨FormalRV.Descent.BandedFrame.bandedFrame_ledger_vanishes_above_band k bits N a ainv anc c (c + 3)
      (by have := h.band_ge_two; omega) le_rfl,
   FormalRV.Descent.BandedFrame.bandedFrame_ledger_nonzero_at_band k bits N a ainv anc (c + 1)
      (by omega) (by have := h.proper; omega),
   FormalRV.Descent.BandedC.bandedCBound_lt L (k + 1) c (by omega)⟩

/-! ## §8. GATES. -/

#verify_clean FormalRV.Descent.BandedFrameRSA.log2_eq_of_bounds
#verify_clean FormalRV.Descent.BandedFrameRSA.two_pow_le_of_sq
#verify_clean FormalRV.Descent.BandedFrameRSA.lt_two_pow_of_sq
#verify_clean FormalRV.Descent.BandedFrameRSA.log2_of_phase_register
#verify_clean FormalRV.Descent.BandedFrameRSA.log2_of_basicRelaxed
#verify_clean FormalRV.Descent.BandedFrameRSA.log2_of_basicRelaxed_phase
#verify_clean FormalRV.Descent.BandedFrameRSA.log2_of_basicRelaxed_at
#verify_clean FormalRV.Descent.BandedFrameRSA.ProperCertifying.bound_pos
#verify_clean FormalRV.Descent.BandedFrameRSA.ProperCertifying.gap_pos
#verify_clean FormalRV.Descent.BandedFrameRSA.ProperCertifying.not_coincidence
#verify_clean FormalRV.Descent.BandedFrameRSA.ProperCertifying.variant
#verify_clean FormalRV.Descent.BandedFrameRSA.ProperCertifying.stages_ne
#verify_clean FormalRV.Descent.BandedFrameRSA.ProperCertifying.escapes_RAngle
#verify_clean FormalRV.Descent.BandedFrameRSA.bandedFrame_proper_positive_certificate
#verify_clean FormalRV.Descent.BandedFrameRSA.properCertifying_at_RSA
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_phase_register_forces_log2_2047
#verify_clean FormalRV.Descent.BandedFrameRSA.log2_2048_incompatible_with_phase_4096
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_band_proper_and_positive
#verify_clean FormalRV.Descent.BandedFrameRSA.bandedFrame_certificate_at_RSA
#verify_clean FormalRV.Descent.BandedFrameRSA.pred_sq_mod
#verify_clean FormalRV.Descent.BandedFrameRSA.pred_mul_pred_mod
#verify_clean FormalRV.Descent.BandedFrameRSA.order_pred
#verify_clean FormalRV.Descent.BandedFrameRSA.sq_le_two_mul_pred_sq
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_four_le
#verify_clean FormalRV.Descent.BandedFrameRSA.rsaN_ge_three
#verify_clean FormalRV.Descent.BandedFrameRSA.rsaN_odd
#verify_clean FormalRV.Descent.BandedFrameRSA.rsaN_composite
#verify_clean FormalRV.Descent.BandedFrameRSA.rsaN_sq_lt
#verify_clean FormalRV.Descent.BandedFrameRSA.rsaN_sq_ge
#verify_clean FormalRV.Descent.BandedFrameRSA.rsaN_lt_pow
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_witness_hN2
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_witness_inv
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_witness_basic
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_witness_log2
#verify_clean FormalRV.Descent.BandedFrameRSA.rsa_hypotheses_jointly_satisfiable
#verify_clean FormalRV.Descent.BandedFrameRSA.bandedFrame_certificate_at_RSA_witness
#verify_clean FormalRV.Descent.BandedFrameRSA.witness16385_order
#verify_clean FormalRV.Descent.BandedFrameRSA.witness16385_basic
#verify_clean FormalRV.Descent.BandedFrameRSA.witness16385_hN2
#verify_clean FormalRV.Descent.BandedFrameRSA.witness16385_inv
#verify_clean FormalRV.Descent.BandedFrameRSA.witness16385_log2
#verify_clean FormalRV.Descent.BandedFrameRSA.properCertifying_at_16385
#verify_clean FormalRV.Descent.BandedFrameRSA.bandedFrame_proper_positive_certificate_at_16385
#verify_clean FormalRV.Descent.BandedFrameRSA.hypotheses_jointly_satisfiable_and_band_proper
#verify_clean FormalRV.Descent.BandedFrameRSA.properCertifying_inhabited_at_both_scales
#verify_clean FormalRV.Descent.BandedFrameRSA.properCertifying_at_16385_is_unique
#verify_clean FormalRV.Descent.BandedFrameRSA.properCertifying_at_RSA_band_is_minimal
#verify_clean FormalRV.Descent.BandedFrameRSA.properCertifying_uninhabited_at_toy
#verify_clean FormalRV.Descent.BandedFrameRSA.band_is_a_real_dial

end FormalRV.Descent.BandedFrameRSA
