/-
  FormalRV.Descent.BandedC
  ────────────────────────
  **THE DEPTH-`c` BANDED INVERSE-QFT SHOR VARIANT OVER `RAngleN` — ONE OBJECT THAT IS A VARIANT,
  ANNOTATED, AND CERTIFIED.**

  ## §0.A WHAT THE AUDIT ASKED FOR, AND WHERE IT LANDS

  The audit's remaining gap, verbatim:

  > "the program that has the bound (`exactShorPPMFrameN`, built by `lowerFlatNM`) is NOT built
  > through `StageParametric`, and the program that is an instantiation (`bandedStages`) has NO
  > success bound of either sign … **No object in the repo is simultaneously a variant, annotated,
  > and certified.**"

  `bandedC_variant_annotated_and_certified` (§6) is that object, at every band `c` clearing the
  threshold, and `bandedC_certified_at_RSA2048` is its RSA-scale instance.  **It carries ONE named
  hypothesis** (`IdealRotationProgramAchieves`, §6) whose two missing steps are spelled out below and
  on the predicate itself.  Nothing else is assumed.

  **Why not the `RAngle`-banded route.**  `BandVacuity.band_le_seven_bound_negative` proves the
  banded certificate is NEGATIVE at every band `c ≤ 7`, and `Prims.RAngle_representable_iff` caps
  the four-angle IR's expressible band.  Annotating `VariantDemo.bandedStages` and bolting on a Born
  layer therefore yields an object whose "certificate" is a negative number.  Over `RAngleN` there is
  no cap, and §5.1 locates the exact band at which the certificate turns positive.

  ## §0.B THE FIVE RUNGS, AND WHICH ONE THIS FILE REACHES

  **R1 — all five, with ONE named residual on rung (4)'s ideal side.**

  1. **`bandedCRots m c`** (§1) — the inverse-QFT ladder keeping rungs of distance `≤ c`, over
     `RAngleN`.  Built as `ExactQFTInPPM.cpLadderRots` with a `List.filter` in front of the SAME
     `flatMap` over the SAME control list, so the ladder is not rebuilt.  Coincidence:
     `bandedCRots_eq_exact` gives `bandedCRots m c = ExactQFTInPPM.exactIQFTRots m` (equality of
     `List RotN`, not merely of denotations) for every `c ≥ m − 1`, hence at the brief's `c = m + 1`
     (`bandedCRots_eq_exact_at_succ`, hypothesis-free).  **Which exact object: `exactIQFTRots`, the
     `ExactQFTInPPM` one — NOT `ExactQFTFull.exactIQFTRotsFull`, which additionally contains the
     bit-reversal cascade and is a different list.**
  2. **`bandedCStages`** (§2) — `StageParametric.qpeStages` at stage 3 `= bandedCRots (k+1) c`.
     `StagesOK`, `wf`, both resource columns and the per-branch capstone are SINGLE APPLICATIONS of
     the generic chain.  **New-lemma count for the instantiation: 1** (`bandedCRots_axisOK`, a
     one-liner from `ExactShorPPM.exactIQFTRots_axisOK` through §1.2's membership transport), plus
     the four structural membership lemmas of §1.2 which are facts about the NEW SYNTAX and would be
     needed however the variant were built.  **GENERIC LEMMAS THAT HAD TO CHANGE: ZERO.  Pre-existing
     modules edited: ZERO.**  (`VariantDemo` needed 5; three of its five were the `ofRot` scalar seam
     and the `ofRot` API hole, neither of which arises here because this stage 3 is not an `ofRot`
     image and no `Rot`-level capstone is subsumed.)
  3. **`bandedCProgN`** (§3) — the `lowerFlatNM` annotation, with `countMagicN ⟨d⟩` in closed form
     parametric in `c`, plus the TRADEOFF: `bandedC_ledger_vanishes_above_band` (the ledger is `0` at
     every depth `> c + 2`), `bandedC_ledger_nonzero_at_band` (and POSITIVE at `c + 2`, so the cap is
     tight), `bandedC_ledger_mono` / `bandedC_magicT_mono` / `bandedC_length_mono` (monotone in `c`),
     and `bandedC_tradeoff` / `bandedC_tradeoff_strict` (§5.3) stating resource-versus-accuracy as
     one theorem, strictly at one band step.
  4. **The error** (§4) — `‖denoteSeq w (exactIQFTRots m) − denoteSeq w (bandedCRots m c)‖ ≤ m·π/2^c`
     (`norm_bandedCRots_error`), and hence the same for the WHOLE four-stage rotation program
     (`norm_bandedCStages_error`).  Then the ε-chain: `OpNormBridge.l2dist_mul_le_opNorm_of_le` →
     `StateTransfer.state_transfer_compose`, giving `P ≥ P₀ − 2·ε(c)` (`bandedC_success_ge`).
     That theorem carries only `k + 1 ≤ w` and `l2norm s ≤ 1`: `state_transfer_compose`'s
     divisibility side condition is `Nat.pow_dvd_pow` and BOTH of its normalisation side conditions
     are discharged by `l2norm_denoteSeq_mul_le_one` (a rotation program is a contraction, §4.1).
  5. **The threshold** (§5.1) — `min_certifying_band_N15` (band 17 at `N = 15`, `m = 8`; no band
     `≤ 16`) and `min_certifying_band_RSA` (band 63 at `L = 2048`, `m = 4096`; no band `≤ 62`), plus
     `certifying_band_escapes_RAngle`: at EVERY scale, a positive certificate forces `c ≥ 7`, so the
     variant's own deepest kept rung needs `π/2^(c+2)` with `c + 2 ≥ 9`, which no single `RAngle`
     denotes.

  ## §0.C ⚠ THREE HONEST CORRECTIONS TO THE BRIEF'S NUMBERS

  1. **THE THRESHOLDS ARE 17 AND 63, NOT 18 AND 64.**  The brief's budget was `m·(2π/2^c)`
     (`BandVacuity.bandEps m c`).  §4 analyses the rung and finds `m·(π/2^c)` — a factor of two
     tighter, because a ladder rung's controlled phase is `−π/2^d`, not `2π/2^d`.  `bandedCEps m c`
     is DEFINED as `BandVacuity.bandEps m (c + 1)` so that every piece of `BandVacuity`'s threshold
     arithmetic is reused with a shift of one and nothing is re-derived.  With the brief's cruder
     budget the numbers would be 18 and 64; both are recorded, and the file proves the ones it
     actually derives.
  2. **AT `N = 15` THE FAMILY DEGENERATES, AND THAT IS A THEOREM.**  An 8-wire phase register has no
     rung deeper than distance 7, so every band `c ≥ 7` gives back the EXACT ladder.  The certifying
     threshold is 17.  `toy_scale_only_exact_certifies` proves: at `N = 15`, every band with a
     positive certificate satisfies `bandedCRots 8 c = exactIQFTRots 8`.  **So no PROPER intermediate
     variant is certifiable at toy scale.**  At RSA-2048 scale it is the reverse: band 63 against a
     widest rung of 4095, i.e. a 65-deep ladder in place of a 4097-deep one, certified positive.
     `bandedC_certified_at_RSA2048` is stated there for that reason.
  3. **`ApproxQFT.aqft_ladder_error_budget` IS CITED BUT NOT APPLIED.**  It is the `Finset.Ico`-indexed
     twin of §4.4's `geom_tail_le`; the ladder's control list is a `List.range'`, and the
     list/Finset conversion is longer than the induction.  `ApproxQFT.dropRotationError_le` — the
     per-angle half, which is the part that could actually drift — IS applied, in
     `norm_cpRungRots_sub_one`, and it is the only source of the constant.
     `ApproxError.prod_dist_le` is likewise cited rather than applied: it consumes two lists of EQUAL
     length, and what is dropped here is a whole three-rotation rung, so its inductive step is
     re-run at block granularity as `flatMap_drop_error`.  Its contraction side conditions
     (`Approx.prod_norm_le_one`, `DepthPrice.norm_denote_le_one`,
     `UnitaryNorm.norm_one_le_one`) ARE applied.

  ## §0.D ⚠ THE ONE RESIDUAL, PRECISELY

  `bandedC_success_ge` and §6 take `P₀` (resp. `IdealRotationProgramAchieves`) as a HYPOTHESIS: that
  the EXACT rotation program's final state `denoteSeq w (qpeStages …).rots * s` achieves
  `κ/(log₂ N)⁴` under `StateTransfer.probSuccessOfState`.  The repo proves that level for two OTHER
  objects — `FixedBridgeProof.frameSuccessProb_ge_kappa` (a PPM Born ratio) and
  `WholeProgramExact.exactPPMShor_succeeds_relaxed` (`probSuccessOfOp` of `shorProgramOp` at the
  stage matrix `((√2/2)^m / exactIQFTPhase m) • (revPerm m * denoteSeq m (exactIQFTRots m))`).  Two
  steps are missing between them and are NOT supplied here:

  * **STAGE NORMALISATION** — `Complex.abs ((√2/2)^m / exactIQFTPhase m) = 1` (an induction over
    `ExactQFTInPPM.exactCountdownPhase`) together with `‖revPerm m‖ ≤ 1`
    (`DictionaryLeg.revPerm_unitary` + `UnitaryNorm.norm_le_one_of_unitary`), which would turn the
    bare `denoteSeq` into `WholeProgramExact.exactIQFTStage`.
  * **WIDTH PADDING** — `‖Shor.ShiftBaseCom.kronSq X 1‖ ≤ ‖X‖`, carrying a width-`m` operator-norm
    budget to the full Shor register.  `BandVacuity`'s HONEST SCOPE flags exactly this gap for its
    own budget ("the dimension-embedding step is NOT proved here or anywhere in the repo"), and this
    file does not close it either.

  Both are stated on `IdealRotationProgramAchieves`.  **No name in this file promises the residual is
  discharged, and no theorem's conclusion is stronger than its hypotheses.**

  ⚠ **NON-VACUITY, and its limit.**  The capstone's ARITHMETIC hypotheses (threshold cleared) and its
  PROPERNESS hypothesis (`c + 2 ≤ k + 1`, so the object is not the exact ladder) are jointly
  satisfiable at a real modulus: `certified_proper_instance_at_N15` exhibits `log₂ N = 3`, phase
  register `m = 20`, band `c = 18`, with `magicDepth` 20 against the exact ladder's 21 and a strictly
  positive certified bound.  They FAIL to intersect at the algorithm's own 8-wire register
  (`toy_scale_only_exact_certifies`, §6.1).  **`IdealRotationProgramAchieves` itself is NOT
  witnessed** — that is the residual, and the non-vacuity check above deliberately does not claim to
  cover it.

  ## §0.E ⚠ FURTHER HONEST SCOPE

  * **PER-BRANCH AND UN-NORMALISED at the PPM layer**, inherited from `StageParametric` §C.4:
    `bandedCStages_realizes_exactly` is `progDenote … ω …` for ONE outcome function.  §5's success
    statements are NOT about that object — they are about the ROTATION-PROGRAM state
    `denoteSeq w (…).rots * s`.  The two are not welded here; §0.D's residual is exactly that weld.
  * **THE LEDGER IS A STATE COUNT, NOT A PRICE**, inherited from `FrameProgN` §2 verbatim.
    `countMagicN ⟨d⟩` at `d ≥ 4` counts consumed magic states at angle `π/2^d`; nothing here
    produces, distils or prices them (`LowerRotN.deepMagicDepths` / `DepthPrice.SynthesisPrice`,
    undischarged).  No T-count may be read off this file.  What §3 DOES say is that the band `c`
    bounds the DEPTHS at which any such state is consumed.
  * **THE `RAngle` OBSTRUCTION IS AT THE SINGLE-ANGLE LEVEL**, inherited from `Prims.lean:33-38`:
    no single `RAngle` denotes `π/2^(c+2)` for `c ≥ 2`.  A SEQUENCE of `RAngle` rotations realising
    that phase is NOT ruled out, here or anywhere in the repo.
  * **THE BOUND IS A CRUDE OPERATOR-NORM × LIPSCHITZ-2 COMPOSITION**, as `BandVacuity` §7 says at
    length.  Coppersmith 1994 / Barenco et al. 1996 analyse the banded QFT's success probability
    directly and get `≈ log₂ m + O(1)`; that is a TRANSCRIBED number, not derived in this repo, and
    nothing here uses it.  The direction of the looseness is safe: a tighter analysis can only lower
    the threshold, never raise it.
  * **`famWidth`-style wire counts are not claimed**; only the magic ledger and the slot/`T` columns
    of `StageParametric` §4 are.
  * No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` anywhere — in
    particular no `decide` in any theorem with a bound parameter.  The `decide` TOKEN appears only
    inside `countP` predicates and in the `decide_eq_true` / `of_decide_eq_true` lemmas.
  * `#guard` (§7) is the compiled evaluator: corroboration for the parametric theorems, never a
    substitute (`StageParametric` §8's note, inherited).

  ## §0.F REUSE (file:line)

  `StageParametric.lean:170` `StageSpec`, `:209` `StagesOK`, `:265` `prog_wf`, `:279`
  `denoteSeq_rots`, `:352` `SweepUniform`, `:361,370` `prog_cwidth`/`prog_magicT`, `:385`
  `qpeStages`, `:441` `qpeStages_ok`, `:449` `qpeStages_sweepUniform`, `:482`
  `shorProgramOver_realizes_exactly_subsumed`.
  `ExactQFTInPPM.lean:139` `cpRungRots`, `:152` `cpLadderRots`, `:157` `hRots`, `:161`
  `exactLadderRots`, `:164` `exactCountdownRots`, `:170` `exactIQFTRots`, `:286` `quarter_angle`,
  `:295` `cphaseLSB_phaseC`, `:314` `denoteSeq_cpRungRots`, `:573` `mem_cpRungRots_exp`, `:588`
  `magicDepth_hRots`, `:629` `exactIQFT_magicDepth`.
  `ExactShorPPM.lean:786` `AxisOK`, `:874` `exactIQFTRots_axisOK`.
  `PPMProgN.lean:665` `countMagicN`, `:753` `lowerFlatNM`, `:1095` `countMagicN_lowerFlatNM`, plus
  the `eraseMarks` / `progDenoteN` / `wfFromN` transport API.
  `FrameProgN.lean:363` `countMagicN_sweep`, `:421` `magicMarkCount`, `:476` `perRotMagic`, `:508`
  `magicMarkCount_lowerFlatNM`, `:465` `magicMarkCount_map`.
  `DepthPrice.lean:196,207` `norm_rotOf_le_one`/`norm_denote_le_one`, `:458`
  `denoteSeq_eq_prod_reverse`.
  `ApproxError.lean:25` `prod_norm_le_one`.  `UnitaryNorm.lean:62` `norm_one_le_one`.
  `Core/ApproxQFT.lean:44` `dropRotationError_le` (APPLIED), `:75` `aqft_ladder_error_budget`
  (cited, not applied — §0.C.3).
  `OpNormBridge.lean:189` `l2dist_mul_le_opNorm_of_le`.
  `StateTransfer.lean:130` `probSuccessOfState`, `:264` `state_transfer_compose`.
  `BandVacuity.lean:202` `bandEps`, `:247` `certifiedBoundL`, `:253` `bandEps_antitone`, `:262`
  `certifiedBoundL_mono`, `:477` `thresholdNat`, `:488` `threshold_sufficient`, `:619`
  `min_certifying_band_N15_m8`, `:659` `min_certifying_band_L2048_m4096`, `:401,412` the two
  negative results this file's route is designed to escape.
  `Prims.lean:811` `RAngle_representable_iff`.
  `SingleQubitRows.lean:27,34` `phaseC`/`phaseC_add`.
  Cited but NOT applied: `ApproxError.lean:46` `prod_dist_le` (§0.C.3);
  `ExactQFTFull.exactIQFTRotsFull` (§0.B.1 — the coincidence is with `exactIQFTRots`);
  `WholeProgramExact.lean:289,325` `exactIQFTStage`/`exactPPMShor_succeeds_relaxed` and
  `FixedBridgeProof.lean:933` `frameSuccessProb_ge_kappa` (§0.D's residual);
  `DictionaryLeg.lean:198` `revPerm_unitary` (§0.D's first missing step).
-/
import FormalRV.Descent.StageParametric
import FormalRV.Descent.PPMProgN
import FormalRV.Descent.FrameProgN
import FormalRV.Descent.BandVacuity
import FormalRV.Descent.DepthPrice
import FormalRV.Descent.ApproxError
import FormalRV.Descent.OpNormBridge
import FormalRV.Descent.StateTransfer
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.BandedC

open FormalRV.PauliRotation FormalRV.PPM.Prog FormalRV.Framework
open FormalRV.Descent FormalRV.Descent.ExactShorPPM FormalRV.Descent.ExactShorPPMFixed
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.StageParametric
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.RotN (denote denoteSeq denoteSeq_append denoteSeq_cons)
open FormalRV.Descent.PPMProgN
open FormalRV.Resource
open Matrix

/-! ## §1. THE SYNTAX — the depth-`c` band, cut out of the EXACT ladder by a filter.

The ladder is NOT rebuilt.  `ExactQFTInPPM.cpLadderRots n t` is
`(List.range' (t+1) (n-(t+1))).flatMap (fun k => cpRungRots (k - t) t k)`; the banded ladder is the
SAME `flatMap` over the SAME index list with a `filter` in front.  Every structural fact below
(membership, coincidence, depth) is then a one-line consequence of `List.filter`'s API rather than a
re-run of the ladder's inductions. -/

/-- **THE BAND PREDICATE.**  Keep the rung at control `k` for target `t` exactly when its distance
`k − t` is at most `c`. -/
def keptRung (t c k : Nat) : Bool := decide (k - t ≤ c)

/-- **THE DEPTH-`c` BANDED PHASE LADDER FOR ONE TARGET.**  `ExactQFTInPPM.cpLadderRots` with the
control list filtered by `keptRung`.

⚠ The rung at distance `d` is three `RAngleN` rotations at exponent `d + 2`
(`ExactQFTInPPM.cpRungRots`), and `RAngleN` has NO band cap — that is the whole reason this variant
exists.  The `RAngle`-banded ladder (`PauliRotation.aqft2Rots`) is stuck at `d = 1`. -/
def bandedCLadderRots (n t c : Nat) : List RotN :=
  ((List.range' (t + 1) (n - (t + 1))).filter (keptRung t c)).flatMap
    (fun k => cpRungRots (k - t) t k)

/-- One target's banded stage: the banded ladder, then the target's Hadamard.  The Hadamard block
`ExactQFTInPPM.hRots` is REUSED unchanged — banding drops rungs, never Hadamards. -/
def bandedCTargetRots (n t c : Nat) : List RotN := bandedCLadderRots n t c ++ hRots t

/-- The countdown over targets `k−1 … 0`, mirroring `ExactQFTInPPM.exactCountdownRots`. -/
def bandedCCountdownRots (n c : Nat) : Nat → List RotN
  | 0     => []
  | k + 1 => bandedCTargetRots n k c ++ bandedCCountdownRots n c k

/-- **★★★ THE DEPTH-`c` BANDED INVERSE QFT ON `m` WIRES, AS A ROTATION LIST.**  Every rung of
distance `≤ c` kept, every deeper rung dropped, every Hadamard kept. -/
def bandedCRots (m c : Nat) : List RotN := bandedCCountdownRots m c m

/-! ### §1.1 THE COINCIDENCE — at a wide enough band this IS the exact ladder. -/

/-- The filter is the identity once the band covers the widest possible distance. -/
theorem bandedCLadderRots_eq (n t c : Nat) (h : n ≤ c + 1) :
    bandedCLadderRots n t c = cpLadderRots n t := by
  show ((List.range' (t + 1) (n - (t + 1))).filter (keptRung t c)).flatMap _ = _
  rw [List.filter_eq_self.mpr, cpLadderRots]
  intro k hk
  rw [List.mem_range'_1] at hk
  show decide (k - t ≤ c) = true
  exact decide_eq_true (by omega)

theorem bandedCTargetRots_eq (n t c : Nat) (h : n ≤ c + 1) :
    bandedCTargetRots n t c = exactLadderRots n t := by
  rw [bandedCTargetRots, bandedCLadderRots_eq n t c h, exactLadderRots]

theorem bandedCCountdownRots_eq (n c : Nat) (h : n ≤ c + 1) :
    ∀ k, bandedCCountdownRots n c k = exactCountdownRots n k
  | 0     => rfl
  | k + 1 => by
      show bandedCTargetRots n k c ++ bandedCCountdownRots n c k
        = exactLadderRots n k ++ exactCountdownRots n k
      rw [bandedCTargetRots_eq n k c h, bandedCCountdownRots_eq n c h k]

/-- **★★ THE COINCIDENCE, PARAMETRIC.**  At every band `c ≥ m − 1` the depth-`c` banded ladder IS
`ExactQFTInPPM.exactIQFTRots m` — the same `List RotN`, not merely the same denotation.  (Which of
the two exact objects: `exactIQFTRots`, the `ExactQFTInPPM` one, NOT `ExactQFTFull.exactIQFTRotsFull`
— the latter is a different list, with the bit-reversal cascade included.) -/
theorem bandedCRots_eq_exact (m c : Nat) (h : m ≤ c + 1) :
    bandedCRots m c = exactIQFTRots m :=
  bandedCCountdownRots_eq m c h m

/-- **THE COINCIDENCE AT THE BRIEF'S BAND `c = m + 1`.**  Hypothesis-free. -/
theorem bandedCRots_eq_exact_at_succ (m : Nat) : bandedCRots m (m + 1) = exactIQFTRots m :=
  bandedCRots_eq_exact m (m + 1) (by omega)

/-! ### §1.2 EVERY BANDED ROTATION IS AN EXACT ROTATION.

The filter only DELETES, so membership transports.  This is what makes §2's `AxisOK` obligation a
one-liner instead of a re-run of `ExactShorPPM.exactIQFTRots_axisOK`'s five lemmas. -/

theorem mem_cpLadderRots_of_mem {r : RotN} {n t c : Nat} (h : r ∈ bandedCLadderRots n t c) :
    r ∈ cpLadderRots n t := by
  rw [bandedCLadderRots, List.mem_flatMap] at h
  obtain ⟨k, hk, hr⟩ := h
  exact List.mem_flatMap.mpr ⟨k, List.mem_of_mem_filter hk, hr⟩

theorem mem_exactLadderRots_of_mem {r : RotN} {n t c : Nat} (h : r ∈ bandedCTargetRots n t c) :
    r ∈ exactLadderRots n t := by
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append_left _ (mem_cpLadderRots_of_mem h')
  · exact List.mem_append_right _ h'

theorem mem_exactCountdownRots_of_mem {n c : Nat} :
    ∀ (k : Nat) {r : RotN}, r ∈ bandedCCountdownRots n c k → r ∈ exactCountdownRots n k
  | 0,     _, h => by cases h
  | k + 1, _, h => by
      show _ ∈ exactLadderRots n k ++ exactCountdownRots n k
      rcases List.mem_append.mp h with h' | h'
      · exact List.mem_append_left _ (mem_exactLadderRots_of_mem h')
      · exact List.mem_append_right _ (mem_exactCountdownRots_of_mem k h')

/-- **★★ BANDING ONLY DELETES.**  Every rotation of the depth-`c` banded ladder is a rotation of the
EXACT ladder, at every band and every width. -/
theorem mem_exactIQFTRots_of_mem {r : RotN} {m c : Nat} (h : r ∈ bandedCRots m c) :
    r ∈ exactIQFTRots m :=
  mem_exactCountdownRots_of_mem m h

/-! ### §1.3 THE DEPTH CAP — the band controls the angle IR depth exactly.

`c` is not a decoration: it is a HARD ceiling on the rotation depth the variant needs, and §3 turns
that into a magic ledger that vanishes above `c + 2`. -/

theorem exp_le_of_mem_bandedCLadderRots {r : RotN} {n t c : Nat}
    (h : r ∈ bandedCLadderRots n t c) : r.angle.exp ≤ c + 2 := by
  rw [bandedCLadderRots, List.mem_flatMap] at h
  obtain ⟨k, hk, hr⟩ := h
  have hkept : keptRung t c k = true := List.of_mem_filter hk
  have hk' : k - t ≤ c := of_decide_eq_true hkept
  rw [mem_cpRungRots_exp hr]
  omega

theorem exp_le_of_mem_hRots {r : RotN} {t : Nat} (h : r ∈ hRots t) : r.angle.exp ≤ 2 :=
  (magicDepth_le_iff (hRots t) 2).mp (le_of_eq (magicDepth_hRots t)) r h

theorem exp_le_of_mem_bandedCTargetRots {r : RotN} {n t c : Nat}
    (h : r ∈ bandedCTargetRots n t c) : r.angle.exp ≤ c + 2 := by
  rcases List.mem_append.mp h with h' | h'
  · exact exp_le_of_mem_bandedCLadderRots h'
  · exact le_trans (exp_le_of_mem_hRots h') (by omega)

theorem exp_le_of_mem_bandedCCountdownRots {n c : Nat} :
    ∀ (k : Nat) {r : RotN}, r ∈ bandedCCountdownRots n c k → r.angle.exp ≤ c + 2
  | 0,     _, h => by cases h
  | k + 1, _, h => by
      rcases List.mem_append.mp h with h' | h'
      · exact exp_le_of_mem_bandedCTargetRots h'
      · exact exp_le_of_mem_bandedCCountdownRots k h'

/-- **★★ THE BAND IS THE DEPTH.**  The depth-`c` banded ladder needs angle depth at most `c + 2`,
at EVERY width — parametric in both.  Contrast `ExactQFTInPPM.exactIQFT_magicDepth`, which is
`m + 1` and therefore unbounded in the register width. -/
theorem bandedCRots_magicDepth_le (m c : Nat) : magicDepth (bandedCRots m c) ≤ c + 2 :=
  (magicDepth_le_iff _ _).mpr (fun _ hr => exp_le_of_mem_bandedCCountdownRots m hr)

/-- Every target's stage sits inside the countdown that reaches it. -/
theorem mem_bandedCCountdownRots_of_target {n c t : Nat} :
    ∀ (k : Nat), t < k → ∀ {r : RotN},
      r ∈ bandedCTargetRots n t c → r ∈ bandedCCountdownRots n c k
  | 0,     h, _, _  => absurd h (by omega)
  | k + 1, h, _, hr => by
      show _ ∈ bandedCTargetRots n k c ++ bandedCCountdownRots n c k
      by_cases ht : t = k
      · subst ht; exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (mem_bandedCCountdownRots_of_target k (by omega) hr)

/-- **THE DEEPEST RUNG THE BAND KEEPS** — distance `c` from target `0`, at exponent `c + 2`.
Present whenever the register is wide enough to have that rung at all, so `bandedCRots_magicDepth_le`
is TIGHT and the band is not silently empty. -/
theorem deepest_kept_rung_mem (m c : Nat) (hc : 1 ≤ c) (hm : c + 1 ≤ m) :
    (⟨false, ⟨c + 2⟩, [⟨0, PKind.z⟩, ⟨c, PKind.z⟩]⟩ : RotN) ∈ bandedCRots m c := by
  refine mem_bandedCCountdownRots_of_target (t := 0) m (by omega) ?_
  refine List.mem_append_left _ ?_
  rw [bandedCLadderRots, List.mem_flatMap]
  refine ⟨c, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [List.mem_range'_1]; omega
  · show decide (c - 0 ≤ c) = true
    exact decide_eq_true (by omega)
  · show _ ∈ cpRungRots (c - 0) 0 c
    rw [show c - 0 = c from rfl]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **★★ THE DEPTH IS EXACTLY THE BAND.**  Together with `bandedCRots_magicDepth_le`: at every
`1 ≤ c` and every width `m ≥ c + 1` the banded ladder's angle depth is EXACTLY `c + 2`. -/
theorem bandedCRots_magicDepth_eq (m c : Nat) (hc : 1 ≤ c) (hm : c + 1 ≤ m) :
    magicDepth (bandedCRots m c) = c + 2 :=
  le_antisymm (bandedCRots_magicDepth_le m c)
    (le_magicDepth_of_mem (deepest_kept_rung_mem m c hc hm))

/-- **★★★ THE `RAngle` ESCAPE, AS THE REASON THIS VARIANT EXISTS.**  At every band `c ≥ 2` and every
width `m ≥ c + 1` the banded ladder CONTAINS a rotation whose angle no single `RAngle` denotes: the
distance-`c` rung of target `0`, at exponent `c + 2 ≥ 4`.  So `bandedCRots m c` for `c ≥ 2` is
expressible over `RAngleN` and by NO four-angle `Rot` list — `Prims.RAngle_representable_iff` is the
obstruction, reused, not re-derived.

This is the whole reason Route B exists.  The `RAngle`-banded ladder `PauliRotation.aqft2Rots`
cannot express any band above `d = 1`, so it can never reach §5's positivity threshold; over
`RAngleN` the band is unbounded and the threshold is reachable.

⚠ SCOPE, inherited from `Prims.lean:33-38` verbatim: this rules out a SINGLE `RAngle` denoting the
angle, not a SEQUENCE of `RAngle` rotations realising the phase. -/
theorem bandedCRots_escapes_RAngle (m c : Nat) (hc : 2 ≤ c) (hm : c + 1 ≤ m) :
    (⟨false, ⟨c + 2⟩, [⟨0, PKind.z⟩, ⟨c, PKind.z⟩]⟩ : RotN) ∈ bandedCRots m c
      ∧ ¬ magicDepth (bandedCRots m c) ≤ 3
      ∧ ∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (c + 2) := by
  refine ⟨deepest_kept_rung_mem m c (by omega) hm, ?_, fun α hα => by
    have := (FormalRV.Descent.Prims.RAngle_representable_iff (c + 2)).mp ⟨α, hα⟩
    omega⟩
  rw [bandedCRots_magicDepth_eq m c (by omega) hm]
  omega

/-! ## §2. THE VARIANT AS A `StageParametric` INSTANTIATION. -/

/-- **★★★ THE DEPTH-`c` BANDED SHOR VARIANT.**  Literally `StageParametric.qpeStages` at stage 3
`= bandedCRots (k+1) c`.  No new `StageSpec` field, no new predicate: the variant IS an argument. -/
def bandedCStages (k m anc : Nat) (g : Gate) (c : Nat) : StageSpec :=
  qpeStages k m anc g (bandedCRots (k + 1) c)

/-- **★ THE ONE LEMMA THE INSTANTIATION COSTS — stage 3's `AxisOK`.**  Discharged in ONE line from
`ExactShorPPM.exactIQFTRots_axisOK` plus §1.2: banding only deletes, and `AxisOK` is a per-rotation
predicate. -/
theorem bandedCRots_axisOK (n q c : Nat) (hq : q ≤ n) : ∀ r ∈ bandedCRots q c, AxisOK n r :=
  fun _ hr => exactIQFTRots_axisOK n q hq _ (mem_exactIQFTRots_of_mem hr)

theorem bandedCStages_ok (n k m anc c : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    StagesOK n (bandedCStages k m anc g c) :=
  qpeStages_ok n k m anc hk g hops hw _ (bandedCRots_axisOK n (k + 1) c hk)

/-- **★★ WELL FORMED**, from `StageParametric.prog_wf` alone. -/
theorem bandedCStages_wf (n k m anc c : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf ((bandedCStages k m anc g c).prog n) = true :=
  prog_wf (bandedCStages_ok n k m anc c hk g hops hw)

theorem bandedCStages_sweepUniform (k m anc c : Nat) (g : Gate) :
    SweepUniform (bandedCStages k m anc g c).sweep m 0 :=
  qpeStages_sweepUniform k m anc g _

/-- **THE SLOT COLUMN**, from `StageParametric.prog_cwidth`. -/
theorem bandedCStages_cwidth (n k m anc c : Nat) (g : Gate) :
    PPMProg.cwidth ((bandedCStages k m anc g c).prog n)
      = (((bandedCStages k m anc g c).rots).map rotSlotsN).sum + m :=
  prog_cwidth (S := bandedCStages k m anc g c) (bandedCStages_sweepUniform k m anc c g) n

/-- **THE `T` COLUMN**, from `StageParametric.prog_magicT`. -/
theorem bandedCStages_magicT (n k m anc c : Nat) (g : Gate) :
    countMagicT ((bandedCStages k m anc g c).prog n)
      = ((bandedCStages k m anc g c).rots).countP (fun r => decide (3 ≤ r.angle.exp)) := by
  have h := prog_magicT (S := bandedCStages k m anc g c) (bandedCStages_sweepUniform k m anc c g) n
  rwa [Nat.add_zero] at h

/-- **★★★ THE BANDED PER-BRANCH CAPSTONE** — a SINGLE APPLICATION of
`StageParametric.shorProgramOver_realizes_exactly_subsumed`.  Zero new proof steps beyond the
`AxisOK` fact above. -/
theorem bandedCStages_realizes_exactly (n k m anc c : Nat) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n
          (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c)))) ω []
        (shorPPMOver n k m anc g (bandedCRots (k + 1) c))).mulVec
      (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c)))
        (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c))) n ψ)
    = (branchScalarN ω (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c)) 0
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n
            (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c)))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0
              (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c)))) m)).mulVec
        (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c)))
          (ancOutAmpsN ω (qpeRotsOver (k + 1) (gateRots g) (bandedCRots (k + 1) c)) 0) n
          ((denoteSeq n (bandedCRots (k + 1) c) * applyMat n g
              * hLayerMat n (k + 1)).mulVec ψ)) :=
  shorProgramOver_realizes_exactly_subsumed n k m anc g (bandedCRots (k + 1) c) hops hw hk
    (bandedCRots_axisOK n (k + 1) c hk) ω ψ

/-- **THE VARIANT COLLAPSES TO THE EXACT PROGRAM AT A WIDE BAND**, by `§1.1` — so the family is a
genuine interpolation and not a parallel object. -/
theorem bandedCStages_eq_exact (k m anc c : Nat) (g : Gate) (h : k + 1 ≤ c + 1) :
    bandedCStages k m anc g c = qpeStages k m anc g (exactIQFTRots (k + 1)) := by
  rw [bandedCStages, bandedCRots_eq_exact (k + 1) c h]

/-! ## §3. THE ANNOTATED VARIANT AND ITS PER-DEPTH LEDGER.

`FrameProgN.exactShorPPMFrameN`'s recipe, at this variant's stage spec: `lowerFlatNM` in place of
`lowerFlatN`, the measure sweep embedded by `ofPPMStmt`.  Nothing about the annotation layer is
re-derived — `PPMProgN`'s erasure API carries everything across. -/

/-- **★★★ THE ANNOTATED DEPTH-`c` BANDED PROGRAM.**  The magic-annotated twin of
`(bandedCStages k m anc g c).prog n`. -/
noncomputable def bandedCProgN (n k m anc c : Nat) (g : Gate) : PPMProgN :=
  lowerFlatNM n 0 (bandedCStages k m anc g c).rots
    ++ (Prims.measurePhasePPM anc
          (PPMProg.cwidth (lowerFlatN n 0 (bandedCStages k m anc g c).rots)) m).map ofPPMStmt

/-- Annotation is free at the syntax level: erasure returns the un-annotated program's skeleton.
(Shape as in `FrameProgN` §2 — `eraseMarks` on BOTH sides, because the un-annotated program carries
`useT` markers of its own.) -/
theorem eraseMarks_bandedCProgN (n k m anc c : Nat) (g : Gate) :
    eraseMarks (bandedCProgN n k m anc c g)
      = eraseMarks (((bandedCStages k m anc g c).prog n).map ofPPMStmt) := by
  show eraseMarks (lowerFlatNM n 0 ((bandedCStages k m anc g c).rots) ++ _)
      = eraseMarks ((lowerFlatN n 0 ((bandedCStages k m anc g c).rots) ++ _).map ofPPMStmt)
  rw [List.map_append, eraseMarks_append, eraseMarks_append, eraseMarks_lowerFlatNM]
  rfl

/-- **★★ THE TRANSFER THEOREM.**  The annotated program's per-branch operator IS the un-annotated
one's, at every width, outcome stream and trace — so §2's per-branch capstone holds of the annotated
object verbatim. -/
theorem progDenoteN_bandedCProgN (n k m anc c d : Nat) (g : Gate) (ω : Nat → Bool)
    (outs : List Bool) :
    progDenoteN d ω outs (bandedCProgN n k m anc c g)
      = progDenote d ω outs ((bandedCStages k m anc g c).prog n) := by
  rw [← progDenoteN_eraseMarks d ω (bandedCProgN n k m anc c g) outs,
    eraseMarks_bandedCProgN, progDenoteN_eraseMarks, progDenoteN_ofPPMProg]

/-- **THE ANNOTATED PROGRAM IS WELL FORMED**, from §2 through erasure. -/
theorem wfN_bandedCProgN (n k m anc c : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProgN.wfN (bandedCProgN n k m anc c g) = true := by
  show PPMProgN.wfFromN 0 (bandedCProgN n k m anc c g) = true
  rw [← wfFromN_eraseMarks, eraseMarks_bandedCProgN, wfFromN_eraseMarks, wfFromN_map]
  exact bandedCStages_wf n k m anc c hk g hops hw

/-- **★★★ THE PER-DEPTH MAGIC LEDGER OF THE BANDED VARIANT, IN CLOSED FORM, PARAMETRIC IN `c`.**
`FrameProgN.countMagicN_exactShorPPMFrameN`'s shape at this stage spec; the measure sweep is free
(`FrameProgN.countMagicN_sweep`, reused). -/
theorem countMagicN_bandedCProgN (d n k m anc c : Nat) (g : Gate) :
    countMagicN ⟨d⟩ (bandedCProgN n k m anc c g)
      = ((bandedCStages k m anc g c).rots).countP (fun r => decide ((r.angle.exp = 2 ∧ d = 2)
          ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp))) := by
  unfold bandedCProgN
  rw [countMagicN_append, countMagicN_lowerFlatNM,
    FormalRV.Descent.FrameProgN.countMagicN_sweep, Nat.add_zero]

/-- **THE TOTAL MAGIC BILL OF THE BANDED VARIANT**, all angles together
(`FrameProgN.magicMarkCount`, reused). -/
theorem magicMarkCount_bandedCProgN (n k m anc c : Nat) (g : Gate) :
    FormalRV.Descent.FrameProgN.magicMarkCount (bandedCProgN n k m anc c g)
      = (((bandedCStages k m anc g c).rots).map
          (fun r => FormalRV.Descent.FrameProgN.perRotMagic r.angle.exp)).sum := by
  unfold bandedCProgN
  rw [FormalRV.Descent.FrameProgN.magicMarkCount_append,
    FormalRV.Descent.FrameProgN.magicMarkCount_lowerFlatNM,
    FormalRV.Descent.FrameProgN.magicMarkCount_map, Prims.measurePhasePPM_magicT, Nat.add_zero]

/-! ### §3.1 THE BAND CAPS THE LEDGER — the resource half of the tradeoff. -/

/-- The whole stage spec's depth is capped by the band, once `c ≥ 1`: stages 1 and 2 are `ofRot`
images (depth `≤ 3 ≤ c + 2`) and stage 3 is §1.3's. -/
theorem bandedCStages_magicDepth_le (k m anc c : Nat) (g : Gate) (hc : 1 ≤ c) :
    magicDepth (bandedCStages k m anc g c).rots ≤ c + 2 := by
  show magicDepth ((hLayerRots (k + 1)).map ofRot
      ++ ((gateRots g).map ofRot ++ bandedCRots (k + 1) c)) ≤ c + 2
  rw [magicDepth_append, magicDepth_append]
  have h1 := magicDepth_ofRot_map (hLayerRots (k + 1))
  have h2 := magicDepth_ofRot_map (gateRots g)
  have h3 := bandedCRots_magicDepth_le (k + 1) c
  omega

/-- **★★★ THE LEDGER VANISHES ABOVE THE BAND.**  At every depth `d > c + 2` the annotated
depth-`c` banded program consumes NO magic state — unconditionally in the register width, the
oracle and the ancilla base.  This is the resource half of the tradeoff: shrinking `c` shrinks the
set of depths at which the program can consume anything at all. -/
theorem bandedC_ledger_vanishes_above_band (n k m anc c d : Nat) (g : Gate) (hc : 1 ≤ c)
    (hd : c + 3 ≤ d) : countMagicN ⟨d⟩ (bandedCProgN n k m anc c g) = 0 := by
  rw [countMagicN_bandedCProgN]
  refine List.countP_eq_zero.mpr (fun r hr => ?_)
  have hle : r.angle.exp ≤ c + 2 :=
    (magicDepth_le_iff _ _).mp (bandedCStages_magicDepth_le k m anc c g hc) r hr
  simp only [decide_eq_true_eq, not_or, not_and]
  omega

/-- **THE NEGATIVE CONTROL THAT MAKES IT BITE.**  At the very same depth `c + 3` the EXACT program's
ledger is NONZERO, whenever the register is wide enough to have a distance-`(c+1)` rung
(`c + 2 ≤ k + 1`).  So `bandedC_ledger_vanishes_above_band` is a property of the BAND and not of the
depth being unreachable. -/
theorem exact_ledger_nonzero_at_band (n k m anc c : Nat) (g : Gate) (hc : 1 ≤ c)
    (hk : c + 2 ≤ k + 1) :
    0 < countMagicN ⟨c + 3⟩ (lowerFlatNM n 0 (qpeStages k m anc g (exactIQFTRots (k + 1))).rots) := by
  rw [countMagicN_lowerFlatNM]
  refine List.countP_pos_iff.mpr
    ⟨⟨false, ⟨(c + 1) + 2⟩, [⟨0, PKind.z⟩, ⟨c + 1, PKind.z⟩]⟩, ?_, decide_eq_true ?_⟩
  · show _ ∈ (hLayerRots (k + 1)).map ofRot
        ++ ((gateRots g).map ofRot ++ exactIQFTRots (k + 1))
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    exact mem_exactIQFTRots_of_mem
      (deepest_kept_rung_mem (k + 1) (c + 1) (by omega) (by omega))
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · show 3 ≤ c + 1 + 2
      omega
    · omega
    · show c + 3 ≤ c + 1 + 2
      omega

/-! ### §3.2 THE LEDGER IS MONOTONE IN THE BAND.

Widening `c` only ADDS controls to the filter, so every `countP` over the variant's rotation list —
hence every per-depth ledger entry and the total bill — is monotone in `c`.  Proved once, generically
in the counted predicate. -/

/-- **A `countP` over a `filter`ed `flatMap` is monotone in the filter. -/
theorem countP_filter_flatMap_mono {P : RotN → Bool} (f : Nat → List RotN) {p q : Nat → Bool}
    (hpq : ∀ a, p a = true → q a = true) :
    ∀ l : List Nat, ((l.filter p).flatMap f).countP P ≤ ((l.filter q).flatMap f).countP P
  | []     => Nat.le_refl 0
  | a :: t => by
      have ih := countP_filter_flatMap_mono (P := P) f hpq t
      by_cases hp : p a = true
      · have hfp : (a :: t).filter p = a :: t.filter p := by simp [hp]
        have hfq : (a :: t).filter q = a :: t.filter q := by
          simp [hpq a hp]
        rw [hfp, hfq, List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append]
        omega
      · have hfp : (a :: t).filter p = t.filter p := by
          simp only [Bool.not_eq_true] at hp; simp [hp]
        rw [hfp]
        by_cases hq : q a = true
        · have hfq : (a :: t).filter q = a :: t.filter q := by simp [hq]
          rw [hfq, List.flatMap_cons, List.countP_append]
          omega
        · have hfq : (a :: t).filter q = t.filter q := by
            simp only [Bool.not_eq_true] at hq; simp [hq]
          rw [hfq]
          exact ih

theorem countP_bandedCLadderRots_mono (P : RotN → Bool) (n t c c' : Nat) (h : c ≤ c') :
    (bandedCLadderRots n t c).countP P ≤ (bandedCLadderRots n t c').countP P :=
  countP_filter_flatMap_mono _
    (fun a ha => decide_eq_true (le_trans (of_decide_eq_true ha) h)) _

theorem countP_bandedCTargetRots_mono (P : RotN → Bool) (n t c c' : Nat) (h : c ≤ c') :
    (bandedCTargetRots n t c).countP P ≤ (bandedCTargetRots n t c').countP P := by
  show ((bandedCLadderRots n t c ++ hRots t).countP P) ≤ (bandedCLadderRots n t c' ++ hRots t).countP P
  rw [List.countP_append, List.countP_append]
  have := countP_bandedCLadderRots_mono P n t c c' h
  omega

theorem countP_bandedCCountdownRots_mono (P : RotN → Bool) (n c c' : Nat) (h : c ≤ c') :
    ∀ k, (bandedCCountdownRots n c k).countP P ≤ (bandedCCountdownRots n c' k).countP P
  | 0     => Nat.le_refl 0
  | k + 1 => by
      show ((bandedCTargetRots n k c ++ bandedCCountdownRots n c k).countP P)
        ≤ (bandedCTargetRots n k c' ++ bandedCCountdownRots n c' k).countP P
      rw [List.countP_append, List.countP_append]
      have h1 := countP_bandedCTargetRots_mono P n k c c' h
      have h2 := countP_bandedCCountdownRots_mono P n c c' h k
      omega

theorem countP_bandedCRots_mono (P : RotN → Bool) (m c c' : Nat) (h : c ≤ c') :
    (bandedCRots m c).countP P ≤ (bandedCRots m c').countP P :=
  countP_bandedCCountdownRots_mono P m c c' h m

theorem countP_bandedCStages_rots_mono (P : RotN → Bool) (k m anc c c' : Nat) (g : Gate)
    (h : c ≤ c') :
    ((bandedCStages k m anc g c).rots).countP P ≤ ((bandedCStages k m anc g c').rots).countP P := by
  show (((hLayerRots (k + 1)).map ofRot
      ++ ((gateRots g).map ofRot ++ bandedCRots (k + 1) c)).countP P)
    ≤ (((hLayerRots (k + 1)).map ofRot
      ++ ((gateRots g).map ofRot ++ bandedCRots (k + 1) c')).countP P)
  rw [List.countP_append, List.countP_append, List.countP_append, List.countP_append]
  have := countP_bandedCRots_mono P (k + 1) c c' h
  omega

/-- **★★ THE LEDGER SHRINKS WITH THE BAND.**  At EVERY depth `d`, narrowing the band never increases
the annotated program's magic consumption — parametric in every other argument. -/
theorem bandedC_ledger_mono (n k m anc d c c' : Nat) (g : Gate) (h : c ≤ c') :
    countMagicN ⟨d⟩ (bandedCProgN n k m anc c g)
      ≤ countMagicN ⟨d⟩ (bandedCProgN n k m anc c' g) := by
  rw [countMagicN_bandedCProgN, countMagicN_bandedCProgN]
  exact countP_bandedCStages_rots_mono _ k m anc c c' g h

/-- The `T` column of `StageParametric` §4 is monotone in the band too. -/
theorem bandedC_magicT_mono (n k m anc c c' : Nat) (g : Gate) (h : c ≤ c') :
    countMagicT ((bandedCStages k m anc g c).prog n)
      ≤ countMagicT ((bandedCStages k m anc g c').prog n) := by
  rw [bandedCStages_magicT, bandedCStages_magicT]
  exact countP_bandedCStages_rots_mono _ k m anc c c' g h

/-- …and so is the slot column, so the WHOLE compiled program grows monotonically with the band. -/
theorem bandedC_length_mono (n k m anc c c' : Nat) (g : Gate) (h : c ≤ c') :
    ((bandedCStages k m anc g c).rots).length ≤ ((bandedCStages k m anc g c').rots).length := by
  have := countP_bandedCStages_rots_mono (fun _ => true) k m anc c c' g h
  rwa [List.countP_eq_length.mpr (fun _ _ => rfl),
    List.countP_eq_length.mpr (fun _ _ => rfl)] at this

/-! ## §4. THE ERROR — the operator-norm budget of the DROPPED rungs.

This is the accuracy half of the tradeoff, and the only genuinely new analysis in the file.  The
three reused ingredients:

* `Core/ApproxQFT.dropRotationError_le` — the per-angle chord bound `‖e^{iθ} − 1‖ ≤ |θ|`, applied to
  each diagonal entry of a dropped rung (§4.2);
* `Descent/ApproxError.prod_norm_le_one` and `Descent/DepthPrice.norm_denote_le_one` — the
  contraction side conditions (§4.1);
* the telescoping idea of `Descent/ApproxError.prod_dist_le`, re-run at BLOCK granularity in §4.3
  because what is dropped here is a three-rotation rung, not a single matrix factor.

⚠ `ApproxQFT.aqft_ladder_error_budget` is the `Finset.Ico`-indexed twin of §4.4's geometric tail.
It is NOT applied: the ladder's control list is a `List.range'`, not a `Finset.Ico`, and the
list/Finset conversion is longer than the four-line induction `geom_tail_le` runs directly.  The
CONTENT is the same tail `Σ π/2^e ≤ 2π/2^c`; the per-rotation half of the budget, which is the part
that could actually drift, IS `dropRotationError_le` applied. -/

open scoped Matrix.Norms.L2Operator

/-! ### §4.1 Contraction side conditions. -/

/-- Every rotation-list denotation is a contraction: a product of unitaries.
`DepthPrice.norm_denote_le_one` and `Approx.prod_norm_le_one`, composed. -/
theorem norm_denoteSeq_le_one (w : Nat) (rs : List RotN) : ‖denoteSeq w rs‖ ≤ 1 := by
  rw [FormalRV.Descent.DepthPrice.denoteSeq_eq_prod_reverse]
  refine FormalRV.Descent.Approx.prod_norm_le_one FormalRV.Descent.UnitaryNorm.norm_one_le_one _ ?_
  intro U hU
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hU
  exact FormalRV.Descent.DepthPrice.norm_denote_le_one w r

/-- **THE TWO-FACTOR TELESCOPE.**  Perturbing both factors of a product costs at most the sum of the
two perturbations.  (`Approx.prod_dist_le`'s inductive step, isolated: that lemma consumes lists of
EQUAL length, and §4.3 drops whole blocks, so the step is used directly.) -/
theorem norm_mul_sub_mul_le {d : Nat} (A A' B B' : Matrix (Fin d) (Fin d) ℂ)
    (hA : ‖A‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) :
    ‖A * B - A' * B'‖ ≤ ‖B - B'‖ + ‖A - A'‖ := by
  have key : A * B - A' * B' = A * (B - B') + (A - A') * B' := by noncomm_ring
  rw [key]
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) ?_
  nlinarith [norm_nonneg (B - B'), norm_nonneg (A - A'), norm_nonneg A, norm_nonneg B']

/-! ### §4.2 THE COST OF DROPPING ONE RUNG.

A rung is three `Z`-type rotations, so `ExactQFTInPPM.denoteSeq_cpRungRots` presents it as a
DIAGONAL matrix with exactly two distinct entries: `e^{iθ}` and `e^{−3iθ}` at `θ = π/2^(d+2)`.
`Matrix.l2_opNorm_diagonal` turns the operator norm into a sup over those two, and
`ApproxQFT.dropRotationError_le` bounds each. -/

/-- The both-bits-set entry of a rung, in closed form: the factor-4 convention
(`ExactQFTInPPM.quarter_angle`) turns `θ − π/2^d` into `−3θ`. -/
theorem rung_entry_eq (d : Nat) :
    phaseC (Real.pi / 2 ^ (d + 2)) * phaseC (-(Real.pi / 2 ^ d))
      = phaseC (-(3 * (Real.pi / 2 ^ (d + 2)))) := by
  rw [phaseC_add]
  congr 1
  linarith [quarter_angle d]

/-- **★★ THE PRICE OF DROPPING ONE RUNG.**  Replacing the distance-`d` rung by the identity moves
the operator by at most `π/2^d` — the rung's own controlled-phase angle.  Exact, elementary, and
the only place `ApproxQFT.dropRotationError_le` is used. -/
theorem smul_diagonal_sub_one {w : Nat} (z : ℂ) (f : Fin (2 ^ w) → ℂ) :
    z • Matrix.diagonal f - 1 = Matrix.diagonal (fun i => z * f i - 1) := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [Matrix.one_apply]
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, hab]

theorem norm_cpRungRots_sub_one (w d x y : Nat) (hxy : x < y) (hy : y < w) :
    ‖denoteSeq w (cpRungRots d x y) - 1‖ ≤ Real.pi / 2 ^ d := by
  have hq := quarter_angle d
  have hθ0 : (0:ℝ) ≤ Real.pi / 2 ^ (d + 2) := by positivity
  rw [denoteSeq_cpRungRots w d x y hxy hy, cphaseLSB_phaseC, smul_diagonal_sub_one,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
  by_cases hbit : ((i : Nat).testBit x && (i : Nat).testBit y) = true
  · rw [if_pos hbit, rung_entry_eq]
    refine le_trans (FormalRV.Framework.ApproxQFT.dropRotationError_le
      (-(3 * (Real.pi / 2 ^ (d + 2))))) ?_
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [if_neg hbit, mul_one]
    refine le_trans (FormalRV.Framework.ApproxQFT.dropRotationError_le
      (Real.pi / 2 ^ (d + 2))) ?_
    rw [abs_of_nonneg hθ0]
    linarith

/-! ### §4.3 DROPPING BLOCKS FROM A `flatMap` — the telescope. -/

/-- **★★ THE BLOCK-DROP TELESCOPE.**  Deleting, from a `flatMap`, every block whose
index fails a predicate moves the composed denotation by at most the SUM of the deleted blocks'
distances from the identity.  Generic in the block map, the predicate and the per-block budget, so it
serves any "drop whole gadgets" compiler and not only this one. -/
theorem flatMap_drop_error (w : Nat) (f : Nat → List RotN) (p : Nat → Bool) (B : Nat → ℝ) :
    ∀ l : List Nat,
      (∀ k ∈ l, p k = false → ‖denoteSeq w (f k) - 1‖ ≤ B k) →
      ‖denoteSeq w (l.flatMap f) - denoteSeq w ((l.filter p).flatMap f)‖
        ≤ ((l.map (fun k => if p k then (0:ℝ) else B k)).sum)
  | []     => fun _ => by
      show ‖denoteSeq w [] - denoteSeq w []‖ ≤ (0:ℝ)
      rw [sub_self, norm_zero]
  | a :: t => fun hB => by
      have ih := flatMap_drop_error w f p B t (fun k hk => hB k (List.mem_cons_of_mem _ hk))
      by_cases hp : p a = true
      · have hfa : (a :: t).filter p = a :: t.filter p := by simp [hp]
        rw [hfa, List.flatMap_cons, List.flatMap_cons, denoteSeq_append, denoteSeq_append,
          show denoteSeq w (t.flatMap f) * denoteSeq w (f a)
              - denoteSeq w ((t.filter p).flatMap f) * denoteSeq w (f a)
            = (denoteSeq w (t.flatMap f) - denoteSeq w ((t.filter p).flatMap f))
              * denoteSeq w (f a) from by noncomm_ring]
        refine le_trans (norm_mul_le _ _) ?_
        have h1 := norm_denoteSeq_le_one w (f a)
        have h2 : (0:ℝ) ≤ ‖denoteSeq w (t.flatMap f) - denoteSeq w ((t.filter p).flatMap f)‖ :=
          norm_nonneg _
        rw [List.map_cons, List.sum_cons, if_pos hp]
        nlinarith
      · simp only [Bool.not_eq_true] at hp
        have hfa : (a :: t).filter p = t.filter p := by simp [hp]
        rw [hfa, List.flatMap_cons, denoteSeq_append,
          show denoteSeq w ((t.filter p).flatMap f)
            = denoteSeq w ((t.filter p).flatMap f) * 1 from (Matrix.mul_one _).symm]
        refine le_trans (norm_mul_sub_mul_le _ _ _ _ (norm_denoteSeq_le_one w (t.flatMap f))
          FormalRV.Descent.UnitaryNorm.norm_one_le_one) ?_
        have hd := hB a List.mem_cons_self hp
        rw [List.map_cons, List.sum_cons, if_neg (by simp [hp])]
        linarith

/-! ### §4.4 THE GEOMETRIC TAIL. -/

/-- **★ THE DROPPED TAIL, AS A `List.range'` SUM.**  The `Finset.Ico`-indexed twin
is `ApproxQFT.aqft_ladder_error_budget`; the invariant `if e ≤ c then … else …` is what makes the
induction close (a flat `≤ 2π/2^(c+1)` does NOT: the `e > c` step would overshoot). -/
theorem geom_tail_le (c : Nat) :
    ∀ (L e : Nat),
      (((List.range' e L).map (fun j => if j ≤ c then (0:ℝ) else Real.pi / 2 ^ j)).sum)
        ≤ (if e ≤ c then 2 * Real.pi / 2 ^ (c + 1) else 2 * Real.pi / 2 ^ e)
  | 0,     e => by
      show (0:ℝ) ≤ _
      by_cases h : e ≤ c
      · rw [if_pos h]; positivity
      · rw [if_neg h]; positivity
  | L + 1, e => by
      have ih := geom_tail_le c L (e + 1)
      have hstep : (2:ℝ) * Real.pi / 2 ^ (e + 1) = Real.pi / 2 ^ e := by
        rw [pow_succ]; ring
      show (if e ≤ c then (0:ℝ) else Real.pi / 2 ^ e)
          + (((List.range' (e + 1) L).map
              (fun j => if j ≤ c then (0:ℝ) else Real.pi / 2 ^ j)).sum) ≤ _
      by_cases h : e ≤ c
      · rw [if_pos h, if_pos h, zero_add]
        by_cases h' : e + 1 ≤ c
        · rw [if_pos h'] at ih; exact ih
        · rw [if_neg h'] at ih
          refine le_trans ih (le_of_eq ?_)
          rw [show e + 1 = c + 1 from by omega]
      · rw [if_neg h, if_neg h]
        rw [if_neg (by omega : ¬ (e + 1 ≤ c)), hstep] at ih
        have h2 : (2:ℝ) * Real.pi / 2 ^ e = 2 * (Real.pi / 2 ^ e) := by ring
        linarith

/-- Reindexing the control list to DISTANCES: `k ↦ k − t` carries `range' (t + s) L` to
`range' s L`. -/
theorem sum_map_shift (t : Nat) (G : Nat → ℝ) :
    ∀ (L s : Nat),
      (((List.range' (t + s) L).map (fun k => G (k - t))).sum) = (((List.range' s L).map G).sum)
  | 0,     _ => rfl
  | L + 1, s => by
      show G (t + s - t) + (((List.range' (t + s + 1) L).map (fun k => G (k - t))).sum)
        = G s + (((List.range' (s + 1) L).map G).sum)
      rw [show t + s - t = s from by omega, show t + s + 1 = t + (s + 1) from by omega,
        sum_map_shift t G L (s + 1)]

/-! ### §4.5 ONE TARGET, ONE COUNTDOWN, AND THE WHOLE LADDER. -/

/-- **★★ THE PRICE OF BANDING ONE TARGET'S LADDER: `π/2^c`.**  Independent of the target and of the
register width — the geometric tail is the whole content. -/
theorem norm_ladder_band_error (w n t c : Nat) (hn : n ≤ w) :
    ‖denoteSeq w (cpLadderRots n t) - denoteSeq w (bandedCLadderRots n t c)‖
      ≤ Real.pi / 2 ^ c := by
  have hdrop := flatMap_drop_error w (fun k => cpRungRots (k - t) t k) (keptRung t c)
    (fun k => Real.pi / 2 ^ (k - t)) (List.range' (t + 1) (n - (t + 1)))
    (fun k hk _ => by
      rw [List.mem_range'_1] at hk
      exact norm_cpRungRots_sub_one w (k - t) t k (by omega) (by omega))
  have hsum : (((List.range' (t + 1) (n - (t + 1))).map
        (fun k => if keptRung t c k then (0:ℝ) else Real.pi / 2 ^ (k - t))).sum)
      ≤ Real.pi / 2 ^ c := by
    have hshift := sum_map_shift t (fun j => if j ≤ c then (0:ℝ) else Real.pi / 2 ^ j)
      (n - (t + 1)) 1
    have hcongr : ((List.range' (t + 1) (n - (t + 1))).map
          (fun k => if keptRung t c k then (0:ℝ) else Real.pi / 2 ^ (k - t)))
        = ((List.range' (t + 1) (n - (t + 1))).map
          (fun k => if k - t ≤ c then (0:ℝ) else Real.pi / 2 ^ (k - t))) := by
      refine List.map_congr_left (fun k _ => ?_)
      by_cases hk : k - t ≤ c
      · rw [if_pos hk, if_pos (show keptRung t c k = true from decide_eq_true hk)]
      · rw [if_neg hk, if_neg (show ¬ (keptRung t c k = true) from
          fun hc => hk (of_decide_eq_true hc))]
    rw [hcongr, show t + 1 = t + 1 from rfl, hshift]
    have h := geom_tail_le c (n - (t + 1)) 1
    by_cases hc : (1 : Nat) ≤ c
    · rw [if_pos hc] at h
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ]; ring
    · rw [if_neg hc] at h
      refine le_trans h (le_of_eq ?_)
      rw [show c = 0 from by omega]
      norm_num
  exact le_trans hdrop hsum

/-- One target's whole stage: the Hadamard is untouched, so it costs nothing. -/
theorem norm_target_band_error (w n t c : Nat) (hn : n ≤ w) :
    ‖denoteSeq w (exactLadderRots n t) - denoteSeq w (bandedCTargetRots n t c)‖
      ≤ Real.pi / 2 ^ c := by
  show ‖denoteSeq w (cpLadderRots n t ++ hRots t)
      - denoteSeq w (bandedCLadderRots n t c ++ hRots t)‖ ≤ _
  rw [denoteSeq_append, denoteSeq_append,
    show denoteSeq w (hRots t) * denoteSeq w (cpLadderRots n t)
        - denoteSeq w (hRots t) * denoteSeq w (bandedCLadderRots n t c)
      = denoteSeq w (hRots t)
        * (denoteSeq w (cpLadderRots n t) - denoteSeq w (bandedCLadderRots n t c)) from by
      noncomm_ring]
  refine le_trans (norm_mul_le _ _) ?_
  have h1 := norm_denoteSeq_le_one w (hRots t)
  have h2 := norm_ladder_band_error w n t c hn
  have h3 : (0:ℝ) ≤ ‖denoteSeq w (cpLadderRots n t) - denoteSeq w (bandedCLadderRots n t c)‖ :=
    norm_nonneg _
  nlinarith

/-- The countdown accumulates ONE target's price per target. -/
theorem norm_countdown_band_error (w n c : Nat) (hn : n ≤ w) :
    ∀ k, ‖denoteSeq w (exactCountdownRots n k) - denoteSeq w (bandedCCountdownRots n c k)‖
      ≤ (k : ℝ) * (Real.pi / 2 ^ c)
  | 0     => by
      show ‖denoteSeq w [] - denoteSeq w []‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
  | k + 1 => by
      have ih := norm_countdown_band_error w n c hn k
      have hstep := norm_target_band_error w n k c hn
      show ‖denoteSeq w (exactLadderRots n k ++ exactCountdownRots n k)
          - denoteSeq w (bandedCTargetRots n k c ++ bandedCCountdownRots n c k)‖ ≤ _
      rw [denoteSeq_append, denoteSeq_append]
      refine le_trans (norm_mul_sub_mul_le _ _ _ _
        (norm_denoteSeq_le_one w (exactCountdownRots n k))
        (norm_denoteSeq_le_one w (bandedCTargetRots n k c))) ?_
      push_cast
      linarith

/-- **★★★ THE BAND BUDGET OF THE WHOLE INVERSE-QFT STAGE.**  At every band `c`, every ladder width
`m` and every ambient width `w ≥ m`:

    ‖denoteSeq w (exactIQFTRots m) − denoteSeq w (bandedCRots m c)‖ ≤ m · (π/2^c).

Note this is HALF `BandVacuity.bandEps m c = m · (2π/2^c)`: the rung's own controlled-phase angle is
`π/2^d`, not `2π/2^d`.  §5 records the difference and uses the tighter number. -/
theorem norm_bandedCRots_error (w m c : Nat) (hm : m ≤ w) :
    ‖denoteSeq w (exactIQFTRots m) - denoteSeq w (bandedCRots m c)‖
      ≤ (m : ℝ) * (Real.pi / 2 ^ c) :=
  norm_countdown_band_error w m c hm m

/-- **STAGE 3 IS THE ONLY THING THAT MOVES.**  Swapping stage 3 inside a `StageSpec.rots` costs
exactly the stage-3 operator distance: stages 1 and 2 are contractions and factor out.  Generic in
all four lists — reusable by any stage-3 variant. -/
theorem norm_stage3_swap (w : Nat) (prep oracle Q Q' : List RotN) :
    ‖denoteSeq w (prep ++ (oracle ++ Q)) - denoteSeq w (prep ++ (oracle ++ Q'))‖
      ≤ ‖denoteSeq w Q - denoteSeq w Q'‖ := by
  rw [denoteSeq_append, denoteSeq_append, denoteSeq_append, denoteSeq_append,
    show denoteSeq w Q * denoteSeq w oracle * denoteSeq w prep
        - denoteSeq w Q' * denoteSeq w oracle * denoteSeq w prep
      = (denoteSeq w Q - denoteSeq w Q') * (denoteSeq w oracle * denoteSeq w prep) from by
      noncomm_ring]
  refine le_trans (norm_mul_le _ _) ?_
  have hB := norm_denoteSeq_le_one w oracle
  have hC := norm_denoteSeq_le_one w prep
  have hBC : ‖denoteSeq w oracle * denoteSeq w prep‖ ≤ 1 :=
    le_trans (norm_mul_le _ _)
      (by nlinarith [norm_nonneg (denoteSeq w oracle), norm_nonneg (denoteSeq w prep)])
  nlinarith [norm_nonneg (denoteSeq w Q - denoteSeq w Q'),
    norm_nonneg (denoteSeq w oracle * denoteSeq w prep)]

/-- **★★★ …AND OF THE WHOLE FOUR-STAGE PROGRAM.**  Stages 1, 2 and 4 are IDENTICAL between the two
variants, so the whole rotation program's budget is exactly stage 3's. -/
theorem norm_bandedCStages_error (w k m anc c : Nat) (g : Gate) (hk : k + 1 ≤ w) :
    ‖denoteSeq w (qpeStages k m anc g (exactIQFTRots (k + 1))).rots
        - denoteSeq w (bandedCStages k m anc g c).rots‖
      ≤ ((k : ℝ) + 1) * (Real.pi / 2 ^ c) := by
  have h := norm_stage3_swap w ((hLayerRots (k + 1)).map ofRot) ((gateRots g).map ofRot)
    (exactIQFTRots (k + 1)) (bandedCRots (k + 1) c)
  have h2 := norm_bandedCRots_error w (k + 1) c hk
  push_cast at h2
  exact le_trans h h2

/-! ## §5. THE CERTIFIED SUCCESS BOUND, AND THE THRESHOLD — STATED HONESTLY.

The arithmetic is `BandVacuity`'s, REUSED with a shift of one: our budget is
`BandVacuity.bandEps m (c + 1)`, because the rung's own controlled-phase angle is `π/2^d` and not
`2π/2^d`.  Everything `BandVacuity` proves about `certifiedBoundL` — monotonicity, the exact
positivity criterion `band_needed`, the decidable sufficient condition `threshold_sufficient`, and
the two numeric minima — therefore applies here at `c + 1`, and NOTHING of it is re-derived. -/

open FormalRV.SQIRPort (QState κ)
open FormalRV.SQIRPort.ApproxTransfer (l2norm l2dist)
open FormalRV.Descent.StateTransfer (probSuccessOfState state_transfer_compose)

/-- **THE VARIANT'S TRANSFERRED ERROR BUDGET.**  Definitionally `BandVacuity.bandEps m (c + 1)`, so
`BandVacuity`'s arithmetic is inherited rather than copied. -/
noncomputable def bandedCEps (m c : Nat) : ℝ := FormalRV.Descent.BandVacuity.bandEps m (c + 1)

/-- …and it is the number §4 actually proves: `m · (π/2^c)`.  ⚠ HALF `BandVacuity.bandEps m c`.
The lead's crude budget was `m · (2π/2^c)`; §4's rung analysis gives the factor-two-tighter one, and
that is what moves the thresholds below from `18/64` to `17/63`. -/
theorem bandedCEps_eq (m c : Nat) : bandedCEps m c = (m : ℝ) * (Real.pi / 2 ^ c) := by
  show (m : ℝ) * (2 * Real.pi / 2 ^ (c + 1)) = _
  rw [pow_succ]; ring

/-- **★★★ THE BUDGET IS THE ONE §4 PROVES, ON THE VARIANT'S OWN OBJECT.**  Anchor: the definition
above cannot drift from the analysis, because this discharges §4's conclusion by `exact`. -/
theorem bandedCEps_is_the_stage_budget (w k m anc c : Nat) (g : Gate) (hk : k + 1 ≤ w) :
    ‖denoteSeq w (qpeStages k m anc g (exactIQFTRots (k + 1))).rots
        - denoteSeq w (bandedCStages k m anc g c).rots‖ ≤ bandedCEps (k + 1) c := by
  rw [bandedCEps_eq]
  push_cast
  exact norm_bandedCStages_error w k m anc c g hk

theorem bandedCEps_antitone (m : Nat) {c c' : Nat} (h : c ≤ c') :
    bandedCEps m c' ≤ bandedCEps m c :=
  FormalRV.Descent.BandVacuity.bandEps_antitone m (by omega)

/-- Widening the band by one STRICTLY shrinks the budget (at a nonempty phase register). -/
theorem bandedCEps_lt (m c : Nat) (hm : 1 ≤ m) : bandedCEps m (c + 1) < bandedCEps m c := by
  rw [bandedCEps_eq, bandedCEps_eq]
  have hm1 : (0:ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlt : Real.pi / 2 ^ (c + 1) < Real.pi / 2 ^ c := by
    refine div_lt_div_of_pos_left Real.pi_pos (by positivity) ?_
    rw [pow_succ]
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) c]
  exact mul_lt_mul_of_pos_left hlt hm1

/-- **★★★ THE CERTIFIED SUCCESS LOWER BOUND OF THE DEPTH-`c` VARIANT.**  The repo's headline target
`κ/(log₂ N)⁴` minus the Lipschitz-2 transfer of §4's budget — `BandVacuity.certifiedBoundL` at band
`c + 1`. -/
noncomputable def bandedCBound (L m c : Nat) : ℝ :=
  FormalRV.Descent.BandVacuity.certifiedBoundL L m (c + 1)

theorem bandedCBound_eq (L m c : Nat) :
    bandedCBound L m c = κ / (L : ℝ) ^ 4 - 2 * bandedCEps m c := rfl

theorem bandedCBound_mono (L m : Nat) {c c' : Nat} (h : c ≤ c') :
    bandedCBound L m c ≤ bandedCBound L m c' :=
  FormalRV.Descent.BandVacuity.certifiedBoundL_mono L m (by omega)

theorem bandedCBound_lt (L m c : Nat) (hm : 1 ≤ m) :
    bandedCBound L m c < bandedCBound L m (c + 1) := by
  rw [bandedCBound_eq, bandedCBound_eq]
  have := bandedCEps_lt m c hm
  linarith

/-! ### §5.1 THE THRESHOLD — where the bound turns POSITIVE. -/

/-- The decidable sufficient condition, at band `c`: `BandVacuity.threshold_sufficient` shifted. -/
theorem bandedC_positive_of_threshold (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (h : FormalRV.Descent.BandVacuity.thresholdNat m L ≤ 2 ^ (c + 1)) :
    0 < bandedCBound L m c :=
  FormalRV.Descent.BandVacuity.threshold_sufficient L m (c + 1) hL hm h

#guard FormalRV.Descent.BandVacuity.thresholdNat 8 3 == 152280
#guard 2 ^ (16 + 1) < FormalRV.Descent.BandVacuity.thresholdNat 8 3   -- band 16 fails
#guard FormalRV.Descent.BandVacuity.thresholdNat 8 3 ≤ 2 ^ (17 + 1)   -- band 17 clears it
#guard 2 ^ (62 + 1) < FormalRV.Descent.BandVacuity.thresholdNat 4096 2048
#guard FormalRV.Descent.BandVacuity.thresholdNat 4096 2048 ≤ 2 ^ (63 + 1)

/-- **★★★ THE THRESHOLD AT `N = 15` (`log₂ N = 3`, phase register `m = 8`) IS EXACTLY BAND 17.**
No band `c ≤ 16` gives a positive certificate; band 17 does.  Both halves from
`BandVacuity.min_certifying_band_N15_m8`, shifted. -/
theorem min_certifying_band_N15 :
    (∀ c, c ≤ 16 → ¬ (0 < bandedCBound 3 8 c)) ∧ 0 < bandedCBound 3 8 17 :=
  ⟨fun c hc hpos =>
     (FormalRV.Descent.BandVacuity.min_certifying_band_N15_m8).1 (c + 1) (by omega) hpos,
   (FormalRV.Descent.BandVacuity.min_certifying_band_N15_m8).2⟩

/-- **★★★ …AND AT RSA-2048 SCALE (`L = 2048`, `m = 4096`) IT IS EXACTLY BAND 63.** -/
theorem min_certifying_band_RSA :
    (∀ c, c ≤ 62 → ¬ (0 < bandedCBound 2048 4096 c)) ∧ 0 < bandedCBound 2048 4096 63 :=
  ⟨fun c hc hpos =>
     (FormalRV.Descent.BandVacuity.min_certifying_band_L2048_m4096).1 (c + 1) (by omega) hpos,
   (FormalRV.Descent.BandVacuity.min_certifying_band_L2048_m4096).2⟩

/-- **★★★★ THE CERTIFYING REGIME IS OUTSIDE `RAngle` — AT EVERY SCALE, not only the two numeric
ones.**  `BandVacuity.positive_bound_forces_band_ge_eight` (read at band `c + 1`) says a positive
certificate forces `c ≥ 7`.  At any such band the variant's ladder contains the distance-`c` rung,
whose angle `π/2^(c+2)` no single `RAngle` denotes (`Prims.RAngle_representable_iff`, through §1.3),
and whose depth is therefore above the four-angle IR's ceiling.

**So the depth-`c` banded Shor variant is certifiable ONLY over `RAngleN`** — which is exactly why
the `RAngle`-banded route cannot be certified and this one can. -/
theorem certifying_band_escapes_RAngle (L mm c m : Nat) (hL : 1 ≤ L) (hmm : 1 ≤ mm)
    (hpos : 0 < bandedCBound L mm c) (hm : c + 1 ≤ m) :
    7 ≤ c
      ∧ (⟨false, ⟨c + 2⟩, [⟨0, PKind.z⟩, ⟨c, PKind.z⟩]⟩ : RotN) ∈ bandedCRots m c
      ∧ ¬ magicDepth (bandedCRots m c) ≤ 3
      ∧ ∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (c + 2) := by
  have h8 : 8 ≤ c + 1 :=
    FormalRV.Descent.BandVacuity.positive_bound_forces_band_ge_eight L mm (c + 1) hL hmm hpos
  exact ⟨by omega, bandedCRots_escapes_RAngle m c (by omega) hm⟩

/-! ### §5.2 THE ε-CHAIN — operator norm → state distance → success probability. -/

/-- **OPERATOR NORM ⇒ STATE DISTANCE**, at this variant's budget.
`OpNormBridge.l2dist_mul_le_opNorm_of_le`, applied — no new analysis. -/
theorem bandedC_state_dist (w k m anc c : Nat) (g : Gate) (hk : k + 1 ≤ w)
    (s : Matrix (Fin (2 ^ w)) (Fin 1) ℂ) (hs : l2norm s ≤ 1) :
    l2dist (denoteSeq w (bandedCStages k m anc g c).rots * s)
           (denoteSeq w (qpeStages k m anc g (exactIQFTRots (k + 1))).rots * s)
      ≤ bandedCEps (k + 1) c := by
  refine FormalRV.Descent.OpNormBridge.l2dist_mul_le_opNorm_of_le _ _ s _ ?_ hs
  rw [← neg_sub, norm_neg]
  exact bandedCEps_is_the_stage_budget w k m anc c g hk

/-- **THE NORMALISATION SIDE CONDITION, DISCHARGED.**  A rotation program is a contraction (§4.1),
so it does not increase `l2norm` — hence `state_transfer_compose`'s two normalisation hypotheses need
not be assumed.  `OpNormBridge.l2norm_mul_le`, reused. -/
theorem l2norm_denoteSeq_mul_le_one (w : Nat) (rs : List RotN)
    (s : Matrix (Fin (2 ^ w)) (Fin 1) ℂ) (hs : l2norm s ≤ 1) :
    l2norm (denoteSeq w rs * s) ≤ 1 := by
  have h1 := FormalRV.Descent.OpNormBridge.l2norm_mul_le (denoteSeq w rs) s
  have h2 := norm_denoteSeq_le_one w rs
  nlinarith [FormalRV.SQIRPort.ApproxTransfer.l2norm_nonneg s, norm_nonneg (denoteSeq w rs)]

/-- **★★★ THE ε-PARAMETRIC SUCCESS BOUND.**  `StateTransfer.state_transfer_compose` at this
variant's budget: whatever the EXACT rotation program's final state achieves, the depth-`c` banded
one achieves at least that minus `2·ε(c)`.

Only TWO hypotheses beyond the parameters: `k + 1 ≤ w` and `l2norm s ≤ 1`.  The divisibility side
condition is `Nat.pow_dvd_pow` and both normalisation side conditions are the lemma above — none of
the three is assumed.

⚠ `P₀` is a HYPOTHESIS.  See §6's residual: nothing in this file (or, as of this round, in the repo)
connects `FixedBridgeProof.frameSuccessProb_ge_kappa` — a PPM Born ratio — to
`probSuccessOfState` of `denoteSeq w (qpeStages …).rots * s`. -/
theorem bandedC_success_ge (a r N w k m anc c : Nat) (g : Gate) (hk : k + 1 ≤ w)
    (s : Matrix (Fin (2 ^ w)) (Fin 1) ℂ) (hs : l2norm s ≤ 1)
    (P₀ : ℝ)
    (hideal : probSuccessOfState a r N (k + 1)
        (denoteSeq w (qpeStages k m anc g (exactIQFTRots (k + 1))).rots * s) ≥ P₀) :
    probSuccessOfState a r N (k + 1) (denoteSeq w (bandedCStages k m anc g c).rots * s)
      ≥ P₀ - 2 * bandedCEps (k + 1) c :=
  state_transfer_compose a r N (k + 1) (Nat.pow_dvd_pow 2 hk) _ _ P₀ _ hideal
    (l2norm_denoteSeq_mul_le_one w _ s hs) (l2norm_denoteSeq_mul_le_one w _ s hs)
    (bandedC_state_dist w k m anc c g hk s hs)

/-! ### §5.3 ★★★ THE RESOURCE/ACCURACY TRADEOFF, AS THEOREMS. -/

/-- The ledger is nonzero at the band's own depth `c + 2`, whenever the register has that rung. -/
theorem bandedC_ledger_nonzero_at_band (n k m anc c : Nat) (g : Gate) (hc : 1 ≤ c)
    (hk : c + 1 ≤ k + 1) :
    0 < countMagicN ⟨c + 2⟩ (bandedCProgN n k m anc c g) := by
  rw [countMagicN_bandedCProgN]
  refine List.countP_pos_iff.mpr
    ⟨⟨false, ⟨c + 2⟩, [⟨0, PKind.z⟩, ⟨c, PKind.z⟩]⟩, ?_, decide_eq_true ?_⟩
  · show _ ∈ (hLayerRots (k + 1)).map ofRot
        ++ ((gateRots g).map ofRot ++ bandedCRots (k + 1) c)
    exact List.mem_append_right _
      (List.mem_append_right _ (deepest_kept_rung_mem (k + 1) c hc hk))
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · show 3 ≤ c + 2
      omega
    · omega
    · show c + 2 ≤ c + 2
      omega

/-- **★★★ THE TRADEOFF, MONOTONE FORM.**  Narrowing the band never increases the magic ledger at ANY
depth, and never decreases the error budget — hence never increases the certified success bound.
One theorem, both directions, parametric in everything. -/
theorem bandedC_tradeoff (n k m anc d L c c' : Nat) (g : Gate) (h : c ≤ c') :
    countMagicN ⟨d⟩ (bandedCProgN n k m anc c g)
        ≤ countMagicN ⟨d⟩ (bandedCProgN n k m anc c' g)
      ∧ bandedCEps (k + 1) c' ≤ bandedCEps (k + 1) c
      ∧ bandedCBound L (k + 1) c ≤ bandedCBound L (k + 1) c' :=
  ⟨bandedC_ledger_mono n k m anc d c c' g h, bandedCEps_antitone (k + 1) h,
   bandedCBound_mono L (k + 1) h⟩

/-- **★★★★ THE TRADEOFF, STRICT AT ONE BAND STEP — the version that bites.**  At the depth `c + 3`:
the band-`c` program's ledger is ZERO and the band-`(c+1)` program's is POSITIVE; and at the same
band step the budget STRICTLY shrinks and the certified bound STRICTLY improves.  So the band is a
genuine dial, not a monotone statement that could hold vacuously. -/
theorem bandedC_tradeoff_strict (n k m anc L c : Nat) (g : Gate) (hc : 1 ≤ c)
    (hk : c + 2 ≤ k + 1) :
    countMagicN ⟨c + 3⟩ (bandedCProgN n k m anc c g) = 0
      ∧ 0 < countMagicN ⟨c + 3⟩ (bandedCProgN n k m anc (c + 1) g)
      ∧ bandedCEps (k + 1) (c + 1) < bandedCEps (k + 1) c
      ∧ bandedCBound L (k + 1) c < bandedCBound L (k + 1) (c + 1) :=
  ⟨bandedC_ledger_vanishes_above_band n k m anc c (c + 3) g hc le_rfl,
   bandedC_ledger_nonzero_at_band n k m anc (c + 1) g (by omega) (by omega),
   bandedCEps_lt (k + 1) c (by omega),
   bandedCBound_lt L (k + 1) c (by omega)⟩

/-! ## §6. ★★★★★ THE MILESTONE — ONE OBJECT, VARIANT **AND** ANNOTATED **AND** CERTIFIED. -/

/-- **THE ONE RESIDUAL, NAMED AS A PREDICATE SO IT CANNOT BE MISTAKEN FOR A THEOREM.**

The ε-chain of §5.2 needs a starting point: that the EXACT rotation program's final state achieves
the repo's headline success level.  The repo proves that level for `FixedBridgeProof`'s PPM BORN
RATIO (`frameSuccessProb_ge_kappa`) and for `WholeProgramExact.probSuccessOfOp` of
`shorProgramOp … ((√2/2)^m / exactIQFTPhase m) • (revPerm m * denoteSeq m (exactIQFTRots m))`.
Neither is `probSuccessOfState` of `denoteSeq w (qpeStages …).rots * s`.  Two identified steps are
missing and are NOT supplied here:

1. the STAGE NORMALISATION — `|(√2/2)^m / exactIQFTPhase m| = 1` and `‖revPerm m‖ ≤ 1`, turning the
   rotation-list denotation into `WholeProgramExact.exactIQFTStage`;
2. the WIDTH PADDING — `‖kronSq X 1‖ ≤ ‖X‖` for `Shor.ShiftBaseCom.kronSq`, carrying a width-`m`
   operator bound to the full Shor register.

Every §6 statement carries this predicate as a hypothesis, and no name in this file promises it. -/
def IdealRotationProgramAchieves (a r N w k m anc : Nat) (g : Gate)
    (s : Matrix (Fin (2 ^ w)) (Fin 1) ℂ) : Prop :=
  probSuccessOfState a r N (k + 1)
      (denoteSeq w (qpeStages k m anc g (exactIQFTRots (k + 1))).rots * s)
    ≥ κ / (Nat.log2 N : ℝ) ^ 4

/-- **★★ THE VARIANT IS PROPER WHENEVER THE BAND IS BELOW THE REGISTER.**  `magicDepth` separates
them: `c + 2` against `(k+1) + 1`.  Parametric; nothing `decide`d. -/
theorem bandedCRots_ne_exact (k c : Nat) (hc : 1 ≤ c) (hproper : c + 2 ≤ k + 1) :
    bandedCRots (k + 1) c ≠ exactIQFTRots (k + 1) := by
  intro h
  have h1 : magicDepth (bandedCRots (k + 1) c) = c + 2 :=
    bandedCRots_magicDepth_eq (k + 1) c hc (by omega)
  have h2 : magicDepth (exactIQFTRots (k + 1)) = (k + 1) + 1 :=
    exactIQFT_magicDepth (k + 1) (by omega)
  rw [h, h2] at h1
  omega

/-- **★★★★★ THE MILESTONE.**  For the SAME `(k, m, anc, g, c)` and the SAME compiled object:

1. it is a genuine **VARIANT** — its stage-3 list is NOT the exact ladder (`magicDepth` separates
   them), and it is expressible only over `RAngleN`: the angle its deepest kept rung needs is
   denoted by no single `RAngle`;
2. it is **ANNOTATED** — `wfN` holds, its per-depth magic ledger is `countMagicN`'s, that ledger
   VANISHES above the band, and is POSITIVE at the band (so the cap is tight, not vacuous);
3. it is **CERTIFIED** — the success probability of its own rotation-program state is at least
   `bandedCBound (log₂ N) (k+1) c = κ/(log₂ N)⁴ − 2·ε(c)`, and that number is **POSITIVE**.

This is the object the audit said did not exist: "No object in the repo is simultaneously a variant,
annotated, and certified."

⚠ Conjunct 3's ideal side is the hypothesis `hres`, whose two missing steps are named on
`IdealRotationProgramAchieves` above.  Everything else is discharged. -/
theorem bandedC_variant_annotated_and_certified
    (a r N w k m anc c : Nat) (g : Gate) (hk : k + 1 ≤ w)
    (hops : opsOK g = true) (hwid : FormalRV.Resource.width g ≤ w)
    (hc : 2 ≤ c) (hproper : c + 2 ≤ k + 1) (hL : 1 ≤ Nat.log2 N)
    (hthr : FormalRV.Descent.BandVacuity.thresholdNat (k + 1) (Nat.log2 N) ≤ 2 ^ (c + 1))
    (s : Matrix (Fin (2 ^ w)) (Fin 1) ℂ) (hs : l2norm s ≤ 1)
    (hres : IdealRotationProgramAchieves a r N w k m anc g s) :
    bandedCRots (k + 1) c ≠ exactIQFTRots (k + 1)
      ∧ (∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (c + 2))
      ∧ PPMProg.wf ((bandedCStages k m anc g c).prog w) = true
      ∧ PPMProgN.wfN (bandedCProgN w k m anc c g) = true
      ∧ (∀ d, c + 3 ≤ d → countMagicN ⟨d⟩ (bandedCProgN w k m anc c g) = 0)
      ∧ 0 < countMagicN ⟨c + 2⟩ (bandedCProgN w k m anc c g)
      ∧ probSuccessOfState a r N (k + 1) (denoteSeq w (bandedCStages k m anc g c).rots * s)
          ≥ bandedCBound (Nat.log2 N) (k + 1) c
      ∧ 0 < bandedCBound (Nat.log2 N) (k + 1) c := by
  refine ⟨bandedCRots_ne_exact k c (by omega) hproper,
    (bandedCRots_escapes_RAngle (k + 1) c hc (by omega)).2.2,
    bandedCStages_wf w k m anc c hk g hops hwid,
    wfN_bandedCProgN w k m anc c hk g hops hwid,
    fun d hd => bandedC_ledger_vanishes_above_band w k m anc c d g (by omega) hd,
    bandedC_ledger_nonzero_at_band w k m anc c g (by omega) (by omega),
    ?_,
    bandedC_positive_of_threshold (Nat.log2 N) (k + 1) c hL (by omega) hthr⟩
  exact bandedC_success_ge a r N w k m anc c g hk s hs _ hres

/-! ### §6.1 THE TWO SCALES — and the honest asymmetry between them.

⚠ **AT TOY SCALE THE FAMILY DEGENERATES.**  At `N = 15` the phase register is `m = 8` wires, so the
widest rung has distance `7` and every band `c ≥ 7` gives back the EXACT ladder
(`bandedCRots_eq_exact`).  The certifying threshold is `17` (§5.1).  Hence **at `N = 15` the only
certifiable member of the family is the exact ladder itself** — the intermediate variants exist but
none of them certifies.  That is a theorem below, not a caveat.

At RSA-2048 scale it is the other way round: the widest rung has distance `4095` and the threshold
is `63`, so band `63` is a PROPER intermediate — a 65-fold shallower ladder with a positive
certificate. -/

/-- **⚠ THE TOY-SCALE DEGENERACY, PROVED.**  At `N = 15` (`log₂ N = 3`, `m = 8`), every band with a
positive certified bound is `≥ 17`, hence `≥ 7`, hence gives back the exact ladder.  No PROPER
depth-`c` variant is certifiable at this scale. -/
theorem toy_scale_only_exact_certifies (c : Nat) (h : 0 < bandedCBound 3 8 c) :
    17 ≤ c ∧ bandedCRots 8 c = exactIQFTRots 8 := by
  have hc : 17 ≤ c := by
    by_contra hcon
    exact absurd h (min_certifying_band_N15.1 c (by omega))
  exact ⟨hc, bandedCRots_eq_exact 8 c (by omega)⟩

/-- **★★★★ THE RSA-SCALE INSTANCE — a PROPER variant with a POSITIVE certificate.**  Phase register
`m = 4096` (so `k = 4095`), band `c = 63`, `log₂ N = 2048`.  The ladder is `65`-deep instead of
`4097`-deep, it is NOT the exact ladder, its angles leave `RAngle`, its magic ledger vanishes above
depth `65`, and its certified success bound is strictly positive.

⚠ Same single residual `hres`. -/
theorem bandedC_certified_at_RSA2048
    (a r N w m anc : Nat) (g : Gate) (hk : 4096 ≤ w)
    (hops : opsOK g = true) (hwid : FormalRV.Resource.width g ≤ w)
    (hN : Nat.log2 N = 2048)
    (s : Matrix (Fin (2 ^ w)) (Fin 1) ℂ) (hs : l2norm s ≤ 1)
    (hres : IdealRotationProgramAchieves a r N w 4095 m anc g s) :
    bandedCRots 4096 63 ≠ exactIQFTRots 4096
      ∧ (∀ α : RAngle, α.val ≠ Real.pi / 2 ^ 65)
      ∧ PPMProg.wf ((bandedCStages 4095 m anc g 63).prog w) = true
      ∧ PPMProgN.wfN (bandedCProgN w 4095 m anc 63 g) = true
      ∧ (∀ d, 66 ≤ d → countMagicN ⟨d⟩ (bandedCProgN w 4095 m anc 63 g) = 0)
      ∧ 0 < countMagicN ⟨65⟩ (bandedCProgN w 4095 m anc 63 g)
      ∧ probSuccessOfState a r N 4096 (denoteSeq w (bandedCStages 4095 m anc g 63).rots * s)
          ≥ bandedCBound 2048 4096 63
      ∧ 0 < bandedCBound 2048 4096 63 := by
  have h := bandedC_variant_annotated_and_certified a r N w 4095 m anc 63 g hk hops hwid
    (by norm_num) (by norm_num) (by rw [hN]; norm_num)
    (by rw [hN]; norm_num [FormalRV.Descent.BandVacuity.thresholdNat]) s hs hres
  rw [hN] at h
  exact h

/-! ### §6.2 ⚠ NON-VACUITY — the certified regime and the PROPER-variant regime intersect.

A capstone whose two hypothesis families cannot hold together is worthless.  §6.1's toy-scale
degeneracy shows they FAIL to intersect at `(L, m) = (3, 8)`.  They DO intersect as soon as the phase
register is wide enough, and the smallest such instance at `N = 15` is exhibited below. -/

/-- **★★★ A CONCRETE NON-DEGENERATE INSTANCE AT `N = 15`.**  Phase register `m = 20` wires, band
`c = 18`: the threshold is cleared (`235·20·3⁴ = 380700 ≤ 2^19 = 524288`) AND the variant is PROPER
(`18 + 2 ≤ 20`, so its ladder is 20-deep against the exact ladder's 21).  Hence the capstone's
arithmetic hypotheses are jointly satisfiable with a genuinely banded object, at a real modulus.

⚠ This certifies satisfiability of the ARITHMETIC and PROPERNESS hypotheses only.  It says nothing
about `IdealRotationProgramAchieves` (§0.D), which is the residual and is not witnessed anywhere. -/
theorem certified_proper_instance_at_N15 :
    FormalRV.Descent.BandVacuity.thresholdNat 20 3 ≤ 2 ^ (18 + 1)
      ∧ 18 + 2 ≤ 20
      ∧ 0 < bandedCBound 3 20 18
      ∧ bandedCRots 20 18 ≠ exactIQFTRots 20
      ∧ magicDepth (bandedCRots 20 18) = 20
      ∧ magicDepth (exactIQFTRots 20) = 21 := by
  refine ⟨by norm_num [FormalRV.Descent.BandVacuity.thresholdNat], by norm_num, ?_, ?_, ?_, ?_⟩
  · exact bandedC_positive_of_threshold 3 20 18 (by norm_num) (by norm_num)
      (by norm_num [FormalRV.Descent.BandVacuity.thresholdNat])
  · exact bandedCRots_ne_exact 19 18 (by norm_num) (by norm_num)
  · exact bandedCRots_magicDepth_eq 20 18 (by norm_num) (by norm_num)
  · exact exactIQFT_magicDepth 20 (by norm_num)

#guard FormalRV.Descent.BandVacuity.thresholdNat 20 3 == 380700
#guard FormalRV.Descent.BandVacuity.thresholdNat 20 3 ≤ 2 ^ 19
#guard 2 ^ 18 < FormalRV.Descent.BandVacuity.thresholdNat 20 3   -- band 17 would NOT certify here
#guard 18 + 2 ≤ 20                                              -- …and band 18 is still proper
#guard !(18 + 3 ≤ 20)                                           -- band 19 is not: it is the exact one

/-! ## §7. NUMERIC VALIDATION — the syntax, the coincidence, the separation, the ledger.

`#guard` is the compiled evaluator; it corroborates the `rfl`s and the parametric theorems and never
substitutes for them (`StageParametric` §8's note, inherited). -/

/-! **THE COINCIDENCE**, at `m = 4` and `m = 6`, with the ADJACENT-BAND NEGATIVE CONTROL. -/
#guard bandedCRots 4 3 == exactIQFTRots 4
#guard bandedCRots 4 5 == exactIQFTRots 4
#guard bandedCRots 6 5 == exactIQFTRots 6
#guard bandedCRots 4 2 != exactIQFTRots 4
#guard bandedCRots 6 2 != exactIQFTRots 6

/-! **THE DEPTH CAP IS EXACT**, and the exact ladder's is not capped. -/
#guard magicDepth (bandedCRots 8 3) == 5
#guard magicDepth (bandedCRots 8 5) == 7
#guard magicDepth (exactIQFTRots 8) == 9
#guard magicDepth (bandedCRots 8 7) == 9
#guard magicDepth (bandedCRots 8 3) != 9

/-! **THE LEDGER VANISHES ABOVE THE BAND** — and the EXACT ladder's does not, at the very same
depths.  This is the pair that makes §3.1 bite. -/
#guard [6, 7, 8].map (fun d => countMagicN ⟨d⟩ (lowerFlatNM 8 0 (bandedCRots 8 3))) == [0, 0, 0]
#guard countMagicN ⟨5⟩ (lowerFlatNM 8 0 (bandedCRots 8 3)) != 0
-- three rotations per rung; at depth `d` the surviving rungs are those of distance `≥ d − 2`,
-- of which an `8`-wire ladder has `8 − e` at distance `e`: `3·(4+3+2+1)`, `3·(3+2+1)`, `3·(2+1)`.
#guard [6, 7, 8].map (fun d => countMagicN ⟨d⟩ (lowerFlatNM 8 0 (exactIQFTRots 8)))
        == [30, 18, 9]

/-! **THE LEDGER AND THE PROGRAM GROW WITH THE BAND** (the resource half of §5.3, measured). -/
#guard (bandedCRots 8 1).length == 3 * 7 + 8 * (hRots 0).length
#guard (bandedCRots 8 2).length == 3 * 13 + 8 * (hRots 0).length
#guard (bandedCRots 8 3).length == 3 * 18 + 8 * (hRots 0).length
#guard (bandedCRots 8 7).length == 3 * 28 + 8 * (hRots 0).length
#guard (bandedCRots 8 1).length < (bandedCRots 8 2).length
#guard (bandedCRots 8 2).length < (bandedCRots 8 3).length
#guard (bandedCRots 8 3).length < (exactIQFTRots 8).length

/-! **THE VARIANT IS A `StageParametric` INSTANTIATION**, measured on the compiled program. -/
#guard PPMProg.wf ((bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3).prog 9) == true
#guard PPMProg.wf ((bandedCStages 7 8 0 (Gate.CCX 8 9 10) 7).prog 9) == true
#guard (bandedCStages 7 8 0 (Gate.CCX 8 9 10) 7).prog 9
        == (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prog 9
#guard (bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3).prog 9
        != (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prog 9
#guard PPMProg.cwidth ((bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3).prog 9)
        < PPMProg.cwidth ((bandedCStages 7 8 0 (Gate.CCX 8 9 10) 7).prog 9)
#guard countMagicT ((bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3).prog 9)
        < countMagicT ((bandedCStages 7 8 0 (Gate.CCX 8 9 10) 7).prog 9)

/-! **THE `RAngle` ESCAPE IS REAL AND HAS A NEGATIVE CONTROL**: band `1` stays inside the four-angle
IR, band `2` and up does not. -/
#guard magicDepth (bandedCRots 8 1) == 3
#guard (FormalRV.Descent.AngleDepth.toRots? (bandedCRots 8 1)).isSome == true
#guard (FormalRV.Descent.AngleDepth.toRots? (bandedCRots 8 2)).isSome == false
#guard (FormalRV.Descent.AngleDepth.toRots? (bandedCRots 8 3)).isSome == false

/-! **THE TWO SCALES.**  The certifying band at `N = 15` (17) EXCEEDS the widest available rung (7),
so the family degenerates there; at RSA-2048 the certifying band (63) is far below it (4095). -/
#guard 17 > 8 - 1                                   -- toy: threshold above the widest rung
#guard 63 < 4096 - 1                                -- RSA: threshold well below it
#guard 4096 - 1 == 4095

/-! ## §8. ⚠ THE LEDGER — what this file settles, and what it does not.

1. **THE AUDIT'S OBJECT EXISTS.**  `bandedC_variant_annotated_and_certified` is simultaneously a
   variant (conjunct 1–2), annotated (3–6) and certified (7–8), on ONE compiled object, at every
   band clearing the threshold.  ONE named hypothesis (`IdealRotationProgramAchieves`, §0.D).
2. **THE INSTANTIATION COST 1 LEMMA, AND CHANGED NO GENERIC LEMMA.**  `bandedCRots_axisOK` is the
   whole price of §2; `StagesOK`, `wf`, both resource columns and the per-branch capstone are single
   applications.  No pre-existing module was edited.  §1.2's four membership lemmas are facts about
   the new SYNTAX, not about `StageParametric`.
3. **THE ERROR ANALYSIS IS THE NEW WORK** — 9 lemmas in §4 (`norm_denoteSeq_le_one`,
   `norm_mul_sub_mul_le`, `rung_entry_eq`, `smul_diagonal_sub_one`, `norm_cpRungRots_sub_one`,
   `flatMap_drop_error`, `geom_tail_le`, `sum_map_shift`, `norm_stage3_swap`), and it is work
   `VariantDemo` could not have done: over `RAngle` the band is capped and the certificate is
   provably negative, so there was nothing to analyse.
4. **THE THRESHOLD IS 17 / 63, NOT 18 / 64** (§0.C.1), because §4's rung analysis is a factor of two
   tighter than the brief's budget.  Both are recorded; the file proves the ones it derives.
5. **⚠ AT `N = 15` WITH THE ALGORITHM'S OWN 8-WIRE PHASE REGISTER THE FAMILY DEGENERATES**
   (`toy_scale_only_exact_certifies`): every certifying band gives back the exact ladder.  The
   certified and proper-variant regimes DO intersect once the phase register is wider —
   `certified_proper_instance_at_N15` exhibits `(m, c) = (20, 18)` — and at RSA scale the gap is
   enormous (band 63 against a widest rung of 4095).
6. **⚠ THE RESIDUAL IS ONE PREDICATE WITH TWO NAMED MISSING STEPS** (§0.D): stage normalisation and
   width padding.  Neither is attempted here, and the second is the same dimension-embedding gap
   `BandVacuity`'s own HONEST SCOPE flags for its budget.
7. **⚠ WHAT IS NOT CLAIMED**: no T-count (§0.E), no Born layer over PPM branches, no weld between
   §2's per-branch PPM capstone and §5's rotation-program success statement, and no impossibility
   result about SEQUENCES of `RAngle` rotations.

## §9. GATES. -/

#verify_clean FormalRV.Descent.BandedC.bandedCLadderRots_eq
#verify_clean FormalRV.Descent.BandedC.bandedCTargetRots_eq
#verify_clean FormalRV.Descent.BandedC.bandedCCountdownRots_eq
#verify_clean FormalRV.Descent.BandedC.bandedCRots_eq_exact
#verify_clean FormalRV.Descent.BandedC.bandedCRots_eq_exact_at_succ
#verify_clean FormalRV.Descent.BandedC.mem_cpLadderRots_of_mem
#verify_clean FormalRV.Descent.BandedC.mem_exactLadderRots_of_mem
#verify_clean FormalRV.Descent.BandedC.mem_exactCountdownRots_of_mem
#verify_clean FormalRV.Descent.BandedC.mem_exactIQFTRots_of_mem
#verify_clean FormalRV.Descent.BandedC.exp_le_of_mem_bandedCLadderRots
#verify_clean FormalRV.Descent.BandedC.exp_le_of_mem_hRots
#verify_clean FormalRV.Descent.BandedC.exp_le_of_mem_bandedCTargetRots
#verify_clean FormalRV.Descent.BandedC.exp_le_of_mem_bandedCCountdownRots
#verify_clean FormalRV.Descent.BandedC.bandedCRots_magicDepth_le
#verify_clean FormalRV.Descent.BandedC.mem_bandedCCountdownRots_of_target
#verify_clean FormalRV.Descent.BandedC.deepest_kept_rung_mem
#verify_clean FormalRV.Descent.BandedC.bandedCRots_magicDepth_eq
#verify_clean FormalRV.Descent.BandedC.bandedCRots_escapes_RAngle
#verify_clean FormalRV.Descent.BandedC.bandedCRots_axisOK
#verify_clean FormalRV.Descent.BandedC.bandedCStages_ok
#verify_clean FormalRV.Descent.BandedC.bandedCStages_wf
#verify_clean FormalRV.Descent.BandedC.bandedCStages_sweepUniform
#verify_clean FormalRV.Descent.BandedC.bandedCStages_cwidth
#verify_clean FormalRV.Descent.BandedC.bandedCStages_magicT
#verify_clean FormalRV.Descent.BandedC.bandedCStages_realizes_exactly
#verify_clean FormalRV.Descent.BandedC.bandedCStages_eq_exact
#verify_clean FormalRV.Descent.BandedC.eraseMarks_bandedCProgN
#verify_clean FormalRV.Descent.BandedC.progDenoteN_bandedCProgN
#verify_clean FormalRV.Descent.BandedC.wfN_bandedCProgN
#verify_clean FormalRV.Descent.BandedC.countMagicN_bandedCProgN
#verify_clean FormalRV.Descent.BandedC.magicMarkCount_bandedCProgN
#verify_clean FormalRV.Descent.BandedC.bandedCStages_magicDepth_le
#verify_clean FormalRV.Descent.BandedC.bandedC_ledger_vanishes_above_band
#verify_clean FormalRV.Descent.BandedC.exact_ledger_nonzero_at_band
#verify_clean FormalRV.Descent.BandedC.countP_filter_flatMap_mono
#verify_clean FormalRV.Descent.BandedC.countP_bandedCLadderRots_mono
#verify_clean FormalRV.Descent.BandedC.countP_bandedCTargetRots_mono
#verify_clean FormalRV.Descent.BandedC.countP_bandedCCountdownRots_mono
#verify_clean FormalRV.Descent.BandedC.countP_bandedCRots_mono
#verify_clean FormalRV.Descent.BandedC.countP_bandedCStages_rots_mono
#verify_clean FormalRV.Descent.BandedC.bandedC_ledger_mono
#verify_clean FormalRV.Descent.BandedC.bandedC_magicT_mono
#verify_clean FormalRV.Descent.BandedC.bandedC_length_mono
#verify_clean FormalRV.Descent.BandedC.norm_denoteSeq_le_one
#verify_clean FormalRV.Descent.BandedC.norm_mul_sub_mul_le
#verify_clean FormalRV.Descent.BandedC.rung_entry_eq
#verify_clean FormalRV.Descent.BandedC.smul_diagonal_sub_one
#verify_clean FormalRV.Descent.BandedC.norm_cpRungRots_sub_one
#verify_clean FormalRV.Descent.BandedC.flatMap_drop_error
#verify_clean FormalRV.Descent.BandedC.geom_tail_le
#verify_clean FormalRV.Descent.BandedC.sum_map_shift
#verify_clean FormalRV.Descent.BandedC.norm_ladder_band_error
#verify_clean FormalRV.Descent.BandedC.norm_target_band_error
#verify_clean FormalRV.Descent.BandedC.norm_countdown_band_error
#verify_clean FormalRV.Descent.BandedC.norm_bandedCRots_error
#verify_clean FormalRV.Descent.BandedC.norm_stage3_swap
#verify_clean FormalRV.Descent.BandedC.norm_bandedCStages_error
#verify_clean FormalRV.Descent.BandedC.bandedCEps_eq
#verify_clean FormalRV.Descent.BandedC.bandedCEps_is_the_stage_budget
#verify_clean FormalRV.Descent.BandedC.bandedCEps_antitone
#verify_clean FormalRV.Descent.BandedC.bandedCEps_lt
#verify_clean FormalRV.Descent.BandedC.bandedCBound_eq
#verify_clean FormalRV.Descent.BandedC.bandedCBound_mono
#verify_clean FormalRV.Descent.BandedC.bandedCBound_lt
#verify_clean FormalRV.Descent.BandedC.bandedC_positive_of_threshold
#verify_clean FormalRV.Descent.BandedC.min_certifying_band_N15
#verify_clean FormalRV.Descent.BandedC.min_certifying_band_RSA
#verify_clean FormalRV.Descent.BandedC.certifying_band_escapes_RAngle
#verify_clean FormalRV.Descent.BandedC.bandedC_state_dist
#verify_clean FormalRV.Descent.BandedC.l2norm_denoteSeq_mul_le_one
#verify_clean FormalRV.Descent.BandedC.bandedC_success_ge
#verify_clean FormalRV.Descent.BandedC.bandedC_ledger_nonzero_at_band
#verify_clean FormalRV.Descent.BandedC.bandedC_tradeoff
#verify_clean FormalRV.Descent.BandedC.bandedC_tradeoff_strict
#verify_clean FormalRV.Descent.BandedC.bandedCRots_ne_exact
#verify_clean FormalRV.Descent.BandedC.bandedC_variant_annotated_and_certified
#verify_clean FormalRV.Descent.BandedC.toy_scale_only_exact_certifies
#verify_clean FormalRV.Descent.BandedC.bandedC_certified_at_RSA2048
#verify_clean FormalRV.Descent.BandedC.certified_proper_instance_at_N15

end FormalRV.Descent.BandedC
