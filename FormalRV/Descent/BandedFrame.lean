/-
  FormalRV.Descent.BandedFrame
  ────────────────────────────
  **BANDING THE *FIXED* PROGRAM — the depth-`c` banded inverse-QFT variant of the FRAMED
  (bit-reversal-repaired) Shor program, with the ideal side DISCHARGED in the functional the repo
  certifies, and the remaining gap named as a theorem rather than assumed away.**

  ## §0.A THE DEFECT THIS FILE ADDRESSES

  `Descent/BandedC.lean` builds a depth-`c` banded inverse-QFT variant and certifies it — but its
  capstone's ideal side is the predicate `BandedC.IdealRotationProgramAchieves`, whose subject is

      denoteSeq w (qpeStages k m anc g (exactIQFTRots (k+1))).rots * s

  i.e. the **SWAP-FREE** ladder at an ARBITRARY oracle `g`.  That object is proved defective in this
  repo: `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT` gives
  `uc_eval (QFTinv m) = scalar • (revPerm m * denoteSeq m (exactIQFTRots m))` — the swap-free ladder
  is the inverse QFT TIMES a bit-reversal — and `FamBridgeProof.no_scalar_repairs_the_insertion`
  rules out repairing it by a global scalar.  `StateTransfer.probSuccessOfState` reads the
  computational-basis outcome of the very register `revPerm` permutes, so it is not
  `revPerm`-invariant and `IdealRotationProgramAchieves` may be FALSE.

  **The repo's own repair was never in the QFT list.**  `FixedBridgeProof` fixed the program by
  composing the bit-reversal cascade onto the ORACLE GATE (`framedOracleGate = famOracleGate ⨾
  cascadeGate (k+1)`), leaving stage 3 as `exactIQFTRots (k+1)`.  This file therefore bands **THE
  FRAMED PROGRAM**.

  ## §0.B WHAT IS DELIVERED, AND AT WHICH RUNG

  **R1 (all five items), with ONE honest correction to the brief's plan — see §0.C.**

  1. **`bandedFrameStages k bits N a ainv anc c`** (§1) — `StageParametric.qpeStages` at the FRAMED
     oracle with stage 3 `= BandedC.bandedCRots (k+1) c`.  It is `BandedC.bandedCStages` at
     `m := k+1`, `g := framedOracleGate` **ON THE NOSE** (`bandedFrameStages_eq_bandedCStages`,
     `rfl`), so every `BandedC` theorem applies by instantiation.
     **NEW-LEMMA COUNT FOR THE INSTANTIATION: 0.**  §1's eight theorems are four `rfl` anchors and
     four single applications (`BandedC.bandedCStages_ok` at
     `FixedBridgeProof.framedOracleGate_opsOK` / `framedOracleGate_width_le` /
     `PPMSuccessFam.phase_le_famWidth`, then `StageParametric.prog_wf` / `prog_cwidth` /
     `prog_magicT`).  **GENERIC LEMMAS THAT HAD TO CHANGE: ZERO.  PRE-EXISTING MODULES EDITED:
     ZERO.**  (`BandedC` itself cost 1 lemma, `bandedCRots_axisOK`; that lemma is REUSED here.)
  2. **THE COINCIDENCE** (§2) — `bandedFrameStages … c = FrameViaStages.frameStages …` at every
     band `c ≥ k`, an equality of `StageSpec`s, from `BandedC.bandedCStages_eq_exact` alone.
  3. **THE DISCHARGE** (§4) — `bandedFrame_born_ratio_ge_kappa`: at every `c ≥ k` the banded framed
     program's OWN Born ratio is `≥ κ/(log₂ N)⁴`, **with no ideal-side hypothesis**, on
     `FixedBridgeProof`'s three minimal hypotheses only; and `bandedFrame_born_ratio_at_15` is that
     statement HYPOTHESIS-FREE at odd `N = 15`.  ⚠ The functional is the PPM **BORN RATIO**, not
     `probSuccessOfState` — §0.C.
  4. **THE CAPSTONES** (§7) — **TWO** theorems, not one, and §6 proves why one would be VACUOUS:
     `bandedFrame_discharged_capstone` (parametric ∧ annotated ∧ certified, ideal side discharged,
     at `c ≥ k`) and `bandedFrame_variant_capstone` (parametric ∧ annotated ∧ a GENUINE variant ∧
     the ε-transfer, at `2 ≤ c` and `c + 2 ≤ k + 1`).  Free-variable dependency check RUN and
     recorded verbatim in §9 (four perturbations, three rejected, one correctly not a test).
  5. **THE SIGN AND THE SCALE CAVEAT** (§8) — `BandedC`'s thresholds restated (17 at `N = 15`
     with `m = 8`, 63 at RSA-2048 with `m = 4096`), plus `toy_scale_only_the_frame_certifies`:
     at `N = 15` with the algorithm's own 8-wire phase register (`k = 7`) EVERY certifying band is
     `≥ 17 ≥ k`, hence lands in the coincidence band, hence gives back the framed program.  **No toy
     instance is presented as a proper variant.**

  ## §0.C ★★★★★ THE HONEST CORRECTION — THE DISCHARGE CLOSES, BUT NOT WHERE THE BRIEF EXPECTED

  The brief's plan was: at a wide band the ideal side becomes `frameStages`, which carries
  `FixedBridgeProof.frameSuccessProb_ge_kappa` unconditionally, so the ideal-side hypothesis becomes
  a discharge.  **Half of that is right and is delivered (§4.2).  The other half is not, and this is
  the finding of the round:**

  * **`frameSuccessProb_ge_kappa` IS NOT A `probSuccessOfState` STATEMENT.**  It is a PPM **Born
    ratio**: accepting Born weight over total Born weight, both `PPMBorn.sumSlots` of `PPMBorn.nrm2`
    of the program's own `progDenoteN` branch operators over its own `cwidthN` branches.
    `BandedC`'s ε-chain (`StateTransfer.state_transfer_compose`) is about
    `probSuccessOfState a r N (k+1) (denoteSeq w S.rots * s)`.  **The two are different functionals
    of the same program**, and §5.2 names three independent mismatches, each proved or cited:
      1. **THE READOUT REGISTER FRAME.**  `prob_partial_meas` reads the measured register as the
         **HIGH** bits (`ApproxTransfer.jointIdx h x y = x·(full/2^m) + y`); the PPM lowering's phase
         register is the **LOW** `k+1` wires (`PPMSuccess.phaseMarg m w v` selects `j % 2^m = w`).
         `readout_frames_differ` and `readout_functionals_differ` (§5.3) exhibit an index — and a
         state — on which the two readouts disagree.  This is a PROVED separation, not a worry.
      2. **RATIO versus SUM.**  The Born ratio has a denominator (`PPMBorn.bornTotalPPM`);
         `probSuccessOfState` does not.
      3. **THE BIT-REVERSED SCORE.**  `FixedBridgeProof.frameAcceptWeight_eq` scores
         `r_found (bitReverseVal (k+1) x)` against `phaseMarg (k+1) x`.
  * **THE DISCHARGE BAND CONTAINS NO PROPER VARIANT** (`discharge_band_excludes_properness`, §6):
    `k ≤ c` forces `¬ (c + 2 ≤ k + 1)`, and at every such `c` the object IS `frameStages`.  So §4.2's
    unconditional certificate is a certificate for the EXACT framed program; the `−2·bandedCEps`
    form of it (`bandedFrame_born_ratio_ge_kappa_minus_eps`) is PURE SLACK and is labelled as such.

  **WHAT THIS ROUND NEVERTHELESS BUYS.**  `BandedC`'s residual was "the ideal object may be FALSE"
  (a defective program).  This file's residual is "the ideal object is the repo's REPAIRED program,
  which the repo certifies — in a different functional".  `IdealFramedRotationAchieves` (§5) is
  therefore a strictly better-founded hypothesis than `BandedC.IdealRotationProgramAchieves`, and the
  gap between it and a theorem is now ONE named bridge (Born ratio ⟷ `probSuccessOfState`) with a
  measured obstruction, instead of the two steps `BandedC` §0.D names — which belong to the OTHER
  route (through `WholeProgramExact.probSuccessOfOp` of `shorProgramOp`) and are NOT this route's
  residual.  ⚠ `BandedC` §0.D's suggested discharge route is also not viable as stated: an operator
  norm bound cannot turn `X` into `revPerm · X`; that is an OBJECT difference.

  ## §0.D ⚠ HONEST SCOPE (inherited, and stated because every number here carries it)

  * **PER-BRANCH AND UN-NORMALISED AT THE PPM LAYER**, from `StageParametric` §C.4 and
    `FrameViaStages` §B.
  * **THE LEDGER IS A STATE COUNT, NOT A PRICE** (`FrameProgN` §2, verbatim).  No T-count follows.
  * **STAGE 4 STILL HAS NO BORN LAYER** inside `StageParametric`; conjunct 8 of Capstone A is
    TRANSPORTED from `FrameProgN.frameSuccessProbN_ge_kappa_minimal`, not proved by the parametric
    layer (`FrameViaStages` §B.2, inherited unchanged).
  * **THE ε-BOUND IS A CRUDE OPERATOR-NORM × LIPSCHITZ-2 COMPOSITION** (`BandVacuity` §7,
    `BandedC` §0.E).  A tighter analysis can only lower the thresholds, never raise them.
  * **`famWidth` IS PESSIMISTIC**; no wire count may be read off it.
  * No `sorry`, no `axiom`, no `native_decide`, no `admit`, and **no `by decide` anywhere** — in
    particular none in any theorem with a bound parameter.  ⚠ The TOKEN `decide` occurs in exactly
    two roles below, neither of them the tactic: inside `List.countP` predicates (the `Bool`-valued
    function), and inside one `#guard`'s `List.map` (§10's last guard, again the function).
  * `#guard` (§10) is the compiled evaluator: corroboration, never a substitute.  ⚠ The frame
    instance is not `#guard`-able (`exactShorPPMFrame` is `noncomputable`), so §10 runs at the
    vanilla `BandedC.bandedCStages`, where §2's and §3.0's theorems are the same theorems.

  ## §0.E REUSE (file:line) — nothing below is re-derived

  `BandedC.lean:244` `bandedCRots`, `:274` `bandedCRots_eq_exact`, `:411` `bandedCStages`, `:417`
  `bandedCRots_axisOK`, `:420` `bandedCStages_ok`, `:431` `bandedCStages_sweepUniform`, `:477`
  `bandedCStages_eq_exact`, `:489` `bandedCProgN`, `:563` `bandedC_ledger_vanishes_above_band`,
  `:665` `bandedC_ledger_mono`, `:993` `bandedCEps`, `:998` `bandedCEps_eq`, `:1004`
  `bandedCEps_is_the_stage_budget`, `:1028` `bandedCBound`, `:1047`
  `bandedC_positive_of_threshold`, `:1061` `min_certifying_band_N15`, `:1068`
  `min_certifying_band_RSA`, `:1126` `bandedC_success_ge`, `:1140`
  `bandedC_ledger_nonzero_at_band`, `:1208` `bandedCRots_ne_exact`, `:1274`
  `toy_scale_only_exact_certifies`, `:1321` `certified_proper_instance_at_N15`, `:397`
  `bandedCRots_escapes_RAngle`.
  `FrameViaStages.lean:155` `frameStages`, `:166` `frameStages_prog`, `:237` `stagesProgN`, `:251`
  `prefix_cwidthN`, `:263` `eraseMarks_stagesProgN`, `:272` `progDenoteN_stagesProgN`, `:284`
  `wfN_stagesProgN`, `:300` `ancAmpsOfProg_stagesProgN`, `:310` `countMagicN_stagesProgN`, `:322`
  `magicMarkCount_stagesProgN`, `:389` `frameStages_progN`.
  `FrameProgN.lean:110` `exactShorPPMFrameN`, `:271` `frameSuccessProbN`, `:622`
  `frameSuccessProbN_is_the_programs_own_ratio` (the `rfl` §4's anchor rides on), `:739`
  `frameSuccessProbN_ge_kappa_minimal`, `:771` `witness15_four_hypotheses`.
  `FixedBridgeProof.lean:261` `framedOracleGate`, `:266` `exactShorPPMFrame`, `:285,295`
  `framedOracleGate_opsOK`/`_width_le`, `:847` `frameAcceptWeight_eq` (§5.2's residual 3), `:933`
  `frameSuccessProb_ge_kappa`, `:1069` `sizing_of_basicRelaxed`.
  `StageParametric.lean:170` `StageSpec`, `:209` `StagesOK`, `:265` `prog_wf`, `:352`
  `SweepUniform`, `:361,370` `prog_cwidth`/`prog_magicT`, `:385` `qpeStages`, `:409` `qpeStages_prog`.
  `PPMSuccess.lean:334` `phaseMarg` (§5.2's residual 1, LOW frame).
  `Shor/ApproxTransfer.lean:67` `jointIdx`, `:80` `prob_partial_meas_basis_eq` (§5.2's residual 1,
  HIGH frame).
  `QuantumPrimitives.lean:113` `prob_partial_meas`.
  `StateTransfer.lean:130` `probSuccessOfState`, `:264` `state_transfer_compose`.
  `PPMSuccessFam.lean:545,554` `famWidth`/`phase_le_famWidth`.
  `BandVacuity.lean:477` `thresholdNat`.
  Cited but NOT applied: `ExactQFTInPPM.lean:562` `uc_eval_QFTinv_eq_exactIQFT` and
  `FamBridgeProof.lean:523,605` `bridge_iff_residual`/`no_scalar_repairs_the_insertion` (§0.A, why
  `BandedC`'s ideal object is defective); `WholeProgramExact.lean:270` `probSuccessOfOp` (§0.C, the
  OTHER route).
-/
import FormalRV.Descent.BandedC
import FormalRV.Descent.FrameViaStages
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.BandedFrame

open FormalRV.PauliRotation FormalRV.PPM.Prog FormalRV.Framework
open FormalRV.Descent FormalRV.Descent.ExactShorPPM FormalRV.Descent.ExactShorPPMFixed
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.StageParametric
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.PPMProgN
open FormalRV.Descent.FrameProgN (exactShorPPMFrameN frameQpeRots frameSuccessProbN
  frameSuccessProbN_ge_kappa_minimal witness15_four_hypotheses magicMarkCount perRotMagic)
open FormalRV.Descent.FrameViaStages (frameStages stagesProgN prefix_cwidthN
  eraseMarks_stagesProgN progDenoteN_stagesProgN wfN_stagesProgN ancAmpsOfProg_stagesProgN
  countMagicN_stagesProgN magicMarkCount_stagesProgN stagesProgN_realizes_exactly
  frameStages_progN frameStages_prog)
open FormalRV.Descent.FixedBridgeProof (framedOracleGate exactShorPPMFrame)
open FormalRV.Descent.PPMSuccessFam (famWidth phase_le_famWidth)
open FormalRV.Descent.PPMSuccess (cascadeWidth ppmWidth ppmInState ppmReadout phaseMarg)
open FormalRV.Descent.PPMBorn (nrm2 sumSlots)
open FormalRV.Descent.BandedC (bandedCRots bandedCStages bandedCProgN bandedCEps bandedCBound)
open FormalRV.Resource (countMagicT)
open FormalRV.SQIRPort (κ)
open FormalRV.SQIRPort.ApproxTransfer (l2norm l2dist)
open FormalRV.Descent.StateTransfer (probSuccessOfState)
open Matrix
open scoped Matrix.Norms.L2Operator

/-! ## §1. THE OBJECT — the band, applied to the FRAMED program.

`BandedC` banded `StageParametric.qpeStages k m anc g (exactIQFTRots (k+1))` at an ARBITRARY oracle
`g`.  This file instantiates that family at the ONE oracle the repo's success bound is about:
`FixedBridgeProof.framedOracleGate`, which carries the bit-reversal cascade.  Consequently
§1 is a sequence of INSTANTIATIONS — no `BandedC` lemma is re-derived and nothing generic changed. -/

/-- **★★★ THE DEPTH-`c` BANDED *FRAMED* SHOR STAGE SPEC.**  `StageParametric.qpeStages` at the
FRAMED oracle gate (cascade included) with stage 3 `= BandedC.bandedCRots (k+1) c`.  Stage 1 the
H layer, stage 2 `gateRots (framedOracleGate …)`, stage 4 the `(k+1)`-wire measure-and-reset sweep. -/
def bandedFrameStages (k bits N a ainv anc c : Nat) : StageSpec :=
  qpeStages k (k + 1) anc (framedOracleGate k bits N a ainv) (bandedCRots (k + 1) c)

/-- **★★★ ANCHOR 1 (`rfl`) — THIS IS `BandedC.bandedCStages` AT THE FRAMED GATE.**  Everything
`BandedC` proves about `bandedCStages k m anc g c` therefore applies here by instantiation at
`m := k + 1` and `g := framedOracleGate k bits N a ainv`.  This anchor is the whole reason §1–§4
cost so few new lemmas. -/
theorem bandedFrameStages_eq_bandedCStages (k bits N a ainv anc c : Nat) :
    bandedFrameStages k bits N a ainv anc c
      = bandedCStages k (k + 1) anc (framedOracleGate k bits N a ainv) c := rfl

/-- The stage spec's rotation sequence, spelled out. -/
theorem bandedFrameStages_rots (k bits N a ainv anc c : Nat) :
    (bandedFrameStages k bits N a ainv anc c).rots
      = qpeRotsOver (k + 1) (gateRots (framedOracleGate k bits N a ainv))
          (bandedCRots (k + 1) c) := rfl

/-- **ANCHOR 2 (`rfl`).**  The compiled `PPMProg` at the family register is
`ExactShorPPMFixed.shorPPMOver` at the framed gate and the banded stage 3 — so the object is the
existing lowering of the existing program with ONE list swapped, not a parallel construction. -/
theorem bandedFrameStages_prog (k bits N a ainv anc c : Nat) :
    (bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv)
      = shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc (framedOracleGate k bits N a ainv)
          (bandedCRots (k + 1) c) := rfl

/-- **`StagesOK`, BY INSTANTIATION.**  `BandedC.bandedCStages_ok` at the framed gate's own
`opsOK` / `width ≤ famWidth` facts (`FixedBridgeProof.framedOracleGate_opsOK` /
`framedOracleGate_width_le`) and `PPMSuccessFam.phase_le_famWidth`.  Hypotheses are
`FixedBridgeProof.exactShorPPMFrame_wf`'s, unchanged. -/
theorem bandedFrameStages_ok (k bits N a ainv anc c : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    StagesOK (famWidth k bits N a ainv) (bandedFrameStages k bits N a ainv anc c) :=
  BandedC.bandedCStages_ok (famWidth k bits N a ainv) k (k + 1) anc c
    (phase_le_famWidth k bits N a ainv) (framedOracleGate k bits N a ainv)
    (FixedBridgeProof.framedOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (FixedBridgeProof.framedOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)

/-- Stage 4 binds `k+1` outcome slots and consumes no magic wherever it is placed. -/
theorem bandedFrameStages_sweepUniform (k bits N a ainv anc c : Nat) :
    SweepUniform (bandedFrameStages k bits N a ainv anc c).sweep (k + 1) 0 :=
  BandedC.bandedCStages_sweepUniform k (k + 1) anc c (framedOracleGate k bits N a ainv)

/-- **WELL FORMED**, from `StageParametric.prog_wf` alone. -/
theorem bandedFrameStages_wf (k bits N a ainv anc c : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv)) = true :=
  prog_wf (bandedFrameStages_ok k bits N a ainv anc c hbits hN_pos hN hN2)

/-- **THE SLOT COLUMN**, through the generic layer. -/
theorem bandedFrameStages_cwidth (k bits N a ainv anc c : Nat) :
    PPMProg.cwidth ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv))
      = (((bandedFrameStages k bits N a ainv anc c).rots).map rotSlotsN).sum + (k + 1) :=
  prog_cwidth (bandedFrameStages_sweepUniform k bits N a ainv anc c) (famWidth k bits N a ainv)

/-- **THE `T` COLUMN**, through the generic layer.  ⚠ An UNDER-COUNT of magic consumption
(`FrameProgN.countMagicT_strictly_undercounts`, inherited). -/
theorem bandedFrameStages_magicT (k bits N a ainv anc c : Nat) :
    countMagicT ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv))
      = ((bandedFrameStages k bits N a ainv anc c).rots).countP
          (fun r => decide (3 ≤ r.angle.exp)) := by
  have h := prog_magicT (bandedFrameStages_sweepUniform k bits N a ainv anc c)
    (famWidth k bits N a ainv)
  rwa [Nat.add_zero] at h

/-! ## §2. ★★★ THE COINCIDENCE — at a wide band this IS the framed program.

`BandedC.bandedCRots_eq_exact` is an equality of `List RotN`, so the coincidence lifts to an
equality of `StageSpec`s and hence of every object built from one. -/

/-- **★★★ THE COINCIDENCE, AT THE STAGE-SPEC LEVEL.**  At every band `c ≥ k` (i.e. `c ≥ m − 1` with
`m = k + 1` phase wires) the banded FRAMED spec IS `FrameViaStages.frameStages` — the same
`StageSpec`, not merely the same denotation.  This is what makes §3's ideal side a DISCHARGE. -/
theorem bandedFrameStages_eq_frameStages (k bits N a ainv anc c : Nat) (h : k ≤ c) :
    bandedFrameStages k bits N a ainv anc c = frameStages k bits N a ainv anc :=
  BandedC.bandedCStages_eq_exact k (k + 1) anc c (framedOracleGate k bits N a ainv) (by omega)

/-- …hence the compiled `PPMProg` IS `FixedBridgeProof.exactShorPPMFrame`. -/
theorem bandedFrameStages_prog_eq_frame (k bits N a ainv anc c : Nat) (h : k ≤ c) :
    (bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv)
      = exactShorPPMFrame k bits N a ainv anc := by
  rw [bandedFrameStages_eq_frameStages k bits N a ainv anc c h]
  exact frameStages_prog k bits N a ainv anc

/-! ## §3. THE ANNOTATED VARIANT.

`FrameViaStages.stagesProgN` is the annotated (`PPMProgN.lowerFlatNM`) lowering of a `StageSpec`;
`BandedC.bandedCProgN` is the same object written with the UN-annotated slot base.  §3.0 proves the
two are literally equal, so `BandedC`'s ledger theorems and `FrameViaStages`' generic ones both apply
to one term. -/

/-- **THE ONE BRIDGE BETWEEN THE TWO ANNOTATED SPELLINGS.**  `FrameViaStages.stagesProgN` places
stage 4 at the ANNOTATED prefix's slot base and `BandedC.bandedCProgN` at the UN-annotated one;
markers bind no slots (`FrameViaStages.prefix_cwidthN`), so the two programs are equal.  Generic in
every argument — reusable by any future `bandedCStages` consumer. -/
theorem stagesProgN_bandedCStages (n k m anc c : Nat) (g : Gate) :
    stagesProgN (bandedCStages k m anc g c) n = bandedCProgN n k m anc c g := by
  show lowerFlatNM n 0 ((bandedCStages k m anc g c).rots)
        ++ (Prims.measurePhasePPM anc
            (PPMProgN.cwidthN (lowerFlatNM n 0 ((bandedCStages k m anc g c).rots))) m).map
          ofPPMStmt
      = lowerFlatNM n 0 ((bandedCStages k m anc g c).rots)
        ++ (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0 ((bandedCStages k m anc g c).rots))) m).map ofPPMStmt
  rw [prefix_cwidthN]

/-- **★★★ THE ANNOTATED DEPTH-`c` BANDED FRAMED PROGRAM.**  `FrameViaStages.stagesProgN` at §1's
stage spec, on the family register. -/
noncomputable def bandedFrameProgN (k bits N a ainv anc c : Nat) : PPMProgN :=
  stagesProgN (bandedFrameStages k bits N a ainv anc c) (famWidth k bits N a ainv)

theorem bandedFrameProgN_eq_bandedCProgN (k bits N a ainv anc c : Nat) :
    bandedFrameProgN k bits N a ainv anc c
      = bandedCProgN (famWidth k bits N a ainv) k (k + 1) anc c
          (framedOracleGate k bits N a ainv) :=
  stagesProgN_bandedCStages (famWidth k bits N a ainv) k (k + 1) anc c
    (framedOracleGate k bits N a ainv)

/-- **AT A WIDE BAND THE ANNOTATED PROGRAM IS `FrameProgN.exactShorPPMFrameN`.** -/
theorem bandedFrameProgN_eq_frameProgN (k bits N a ainv anc c : Nat) (h : k ≤ c) :
    bandedFrameProgN k bits N a ainv anc c = exactShorPPMFrameN k bits N a ainv anc := by
  show stagesProgN (bandedFrameStages k bits N a ainv anc c) (famWidth k bits N a ainv) = _
  rw [bandedFrameStages_eq_frameStages k bits N a ainv anc c h]
  exact frameStages_progN k bits N a ainv anc

/-- Annotation is free at the syntax level. -/
theorem eraseMarks_bandedFrameProgN (k bits N a ainv anc c : Nat) :
    eraseMarks (bandedFrameProgN k bits N a ainv anc c)
      = eraseMarks
          (((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv)).map
            ofPPMStmt) :=
  eraseMarks_stagesProgN _ _

/-- The annotated program's per-branch operator IS the un-annotated one's. -/
theorem progDenoteN_bandedFrameProgN (k bits N a ainv anc c d : Nat) (ω : Nat → Bool)
    (outs : List Bool) :
    progDenoteN d ω outs (bandedFrameProgN k bits N a ainv anc c)
      = progDenote d ω outs
          ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv)) :=
  progDenoteN_stagesProgN _ _ _ _ _

theorem wfN_bandedFrameProgN (k bits N a ainv anc c : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProgN.wfN (bandedFrameProgN k bits N a ainv anc c) = true :=
  wfN_stagesProgN (bandedFrameStages_ok k bits N a ainv anc c hbits hN_pos hN hN2)

/-- **THE INPUT STATE IS THE PROGRAM'S OWN.** -/
theorem ancAmpsOfProg_bandedFrameProgN (k bits N a ainv anc c : Nat) :
    ancAmpsOfProg (bandedFrameProgN k bits N a ainv anc c)
      = ancAmpsN ((bandedFrameStages k bits N a ainv anc c).rots) :=
  ancAmpsOfProg_stagesProgN (bandedFrameStages_sweepUniform k bits N a ainv anc c) _

/-- **★★ THE PER-DEPTH MAGIC LEDGER**, in closed form, parametric in the band. -/
theorem countMagicN_bandedFrameProgN (k bits N a ainv anc c d : Nat) :
    countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c)
      = ((bandedFrameStages k bits N a ainv anc c).rots).countP
          (fun r => decide ((r.angle.exp = 2 ∧ d = 2)
            ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp))) :=
  countMagicN_stagesProgN (bandedFrameStages_sweepUniform k bits N a ainv anc c) _ _

/-- **THE TOTAL MAGIC BILL**, angle-blind, in closed form. -/
theorem magicMarkCount_bandedFrameProgN (k bits N a ainv anc c : Nat) :
    magicMarkCount (bandedFrameProgN k bits N a ainv anc c)
      = (((bandedFrameStages k bits N a ainv anc c).rots).map
          (fun r => perRotMagic r.angle.exp)).sum :=
  magicMarkCount_stagesProgN (bandedFrameStages_sweepUniform k bits N a ainv anc c) _

/-- **★★ THE LEDGER VANISHES ABOVE THE BAND**, transported from `BandedC`. -/
theorem bandedFrame_ledger_vanishes_above_band (k bits N a ainv anc c d : Nat) (hc : 1 ≤ c)
    (hd : c + 3 ≤ d) : countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c) = 0 := by
  rw [bandedFrameProgN_eq_bandedCProgN]
  exact BandedC.bandedC_ledger_vanishes_above_band _ k (k + 1) anc c d _ hc hd

/-- **…AND IS POSITIVE AT THE BAND**, so the cap is tight and not vacuous. -/
theorem bandedFrame_ledger_nonzero_at_band (k bits N a ainv anc c : Nat) (hc : 1 ≤ c)
    (hk : c + 1 ≤ k + 1) :
    0 < countMagicN ⟨c + 2⟩ (bandedFrameProgN k bits N a ainv anc c) := by
  rw [bandedFrameProgN_eq_bandedCProgN]
  exact BandedC.bandedC_ledger_nonzero_at_band _ k (k + 1) anc c _ hc hk

/-- **THE LEDGER IS MONOTONE IN THE BAND**, transported. -/
theorem bandedFrame_ledger_mono (k bits N a ainv anc d c c' : Nat) (h : c ≤ c') :
    countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c)
      ≤ countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c') := by
  rw [bandedFrameProgN_eq_bandedCProgN, bandedFrameProgN_eq_bandedCProgN]
  exact BandedC.bandedC_ledger_mono _ k (k + 1) anc d c c' _ h

/-! ## §4. ★★★★★ THE DISCHARGE — the ideal side, in the functional the repo CERTIFIES.

### §4.0 ⚠ READ THIS FIRST: WHICH FUNCTIONAL

The repo certifies the framed program in ONE functional and only one: the **PPM BORN RATIO** —
accepting Born weight over total Born weight, both `PPMBorn.sumSlots` of `PPMBorn.nrm2` of the
program's OWN `progDenoteN` branch operators over its OWN `cwidthN` branches
(`FixedBridgeProof.frameSuccessProb_ge_kappa`, transported to the annotated parametric term by
`FrameProgN.frameSuccessProbN_ge_kappa_minimal` and `FrameViaStages.frameStages_progN`).

`BandedC`'s ε-chain is stated in a DIFFERENT functional: `StateTransfer.probSuccessOfState` of the
rotation-program state `denoteSeq w S.rots * s`.  §4.1–§4.2 discharge the ideal side in the Born
functional, with NO hypothesis; §5 states the ε-chain and NAMES, as theorems, the three reasons the
two functionals are not the same number. -/

/-- **THE FRAMED BORN RATIO, PARAMETRIC IN THE PROGRAM.**  `FrameProgN.frameSuccessProbN`'s body
with the `PPMProgN` as an argument: the branch set, the readout, the input state and the ambient
width are all functions of the FRAMED ORACLE and the family register, which the band does not touch,
so exactly one thing varies here — the program. -/
noncomputable def framedBornRatio (a ainv r N bits k : Nat) (P : PPMProgN)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  sumSlots
        (fun ω => FormalRV.SQIRPort.r_found
            (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
              (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1) r a N
          * nrm2 ((progDenoteN
                (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                ω [] P).mulVec
              (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ)))
        (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1))
        0 (fun _ => false)
      / sumSlots
        (fun ω => nrm2 ((progDenoteN
              (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
              ω [] P).mulVec
            (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ)))
        (PPMProgN.cwidthN P) 0 (fun _ => false)

/-- **★★★ ANCHOR 3 (`rfl`).**  At the framed program this ratio IS `FrameProgN.frameSuccessProbN` —
so §4.2's bound is the repo's own certified number and not a look-alike. -/
theorem framedBornRatio_at_frameProgN (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    framedBornRatio a ainv r N bits k (exactShorPPMFrameN k bits N a ainv anc) ψ
      = frameSuccessProbN a ainv r N bits k anc ψ := rfl

/-- **THE BANDED FRAMED PROGRAM'S BORN RATIO** — the same functional at §3's annotated program. -/
noncomputable def bandedFrameSuccessProbN (a ainv r N bits k anc c : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  framedBornRatio a ainv r N bits k (bandedFrameProgN k bits N a ainv anc c) ψ

/-! ### §4.1 The coincidence, at the level of the number. -/

/-- At every band `c ≥ k` the banded framed program's Born ratio IS the framed program's — because
the two programs are equal (§2, §3). -/
theorem bandedFrameSuccessProbN_eq_frame (a ainv r N bits k anc c : Nat) (h : k ≤ c)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    bandedFrameSuccessProbN a ainv r N bits k anc c ψ
      = frameSuccessProbN a ainv r N bits k anc ψ := by
  show framedBornRatio a ainv r N bits k (bandedFrameProgN k bits N a ainv anc c) ψ = _
  rw [bandedFrameProgN_eq_frameProgN k bits N a ainv anc c h]
  exact framedBornRatio_at_frameProgN a ainv r N bits k anc ψ

/-! ### §4.2 ★★★★★ THE DISCHARGE — NO HYPOTHESIS ON THE IDEAL SIDE. -/

/-- **★★★★★ THE IDEAL SIDE IS A THEOREM, NOT A HYPOTHESIS.**  At every band `c ≥ k`, the depth-`c`
banded FRAMED program's own Born ratio — accepting weight over total weight, both computed from its
own `progDenoteN` branch operators over its own `cwidthN` branches — is `≥ κ/(log₂ N)⁴`.

The only hypotheses are `FixedBridgeProof`'s THREE minimal ones (jointly witnessed at odd `N = 15`
by `FrameProgN.witness15_four_hypotheses`); there is no `IdealRotationProgramAchieves`-style
predicate anywhere in the statement or the proof.

⚠ **AND HERE IS THE PRICE, STATED IN THE SAME BREATH** (§6): the hypothesis `k ≤ c` is exactly the
coincidence band, so at every `c` this theorem covers, the object IS the framed program
(`bandedFrameStages_eq_frameStages`) — nothing is banded.  The discharge is real; it is not yet a
certificate for a PROPER variant.  `discharge_band_excludes_properness` proves the two regimes are
disjoint. -/
theorem bandedFrame_born_ratio_ge_kappa (a ainv r N bits k anc c : Nat) (h : k ≤ c)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    bandedFrameSuccessProbN a ainv r N bits k anc c
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [bandedFrameSuccessProbN_eq_frame a ainv r N bits k anc c h]
  exact frameSuccessProbN_ge_kappa_minimal a ainv r N bits k anc h_basic_r hN2 h_inv

/-- `bandedCEps` is nonnegative, so the `−2ε` form of the bound follows a fortiori.  ⚠ At `c ≥ k`
the ε term is PURE SLACK: the object is the exact framed program and its true distance to the ideal
is `0`.  Stated only because the brief asks for the `κ/(log₂ N)⁴ − 2·bandedCEps` shape; it is not a
tighter fact than §4.2. -/
theorem bandedCEps_nonneg (m c : Nat) : 0 ≤ bandedCEps m c := by
  rw [BandedC.bandedCEps_eq]
  positivity

theorem bandedFrame_born_ratio_ge_kappa_minus_eps (a ainv r N bits k anc c : Nat) (h : k ≤ c)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    bandedFrameSuccessProbN a ainv r N bits k anc c
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 - 2 * bandedCEps (k + 1) c := by
  have h1 := bandedFrame_born_ratio_ge_kappa a ainv r N bits k anc c h h_basic_r hN2 h_inv
  have h2 := bandedCEps_nonneg (k + 1) c
  linarith

/-- **★★★★ HYPOTHESIS-FREE, AT ODD `N = 15`.**  `(a, ainv, r, N, bits, k) = (2, 8, 4, 15, 5, 7)`,
every `anc`, every band `c ≥ 7`. -/
theorem bandedFrame_born_ratio_at_15 (anc c : Nat) (h : 7 ≤ c) :
    bandedFrameSuccessProbN 2 8 4 15 5 7 anc c
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 7 5 15 2 8)
      ≥ κ / (Nat.log2 15 : ℝ) ^ 4 :=
  bandedFrame_born_ratio_ge_kappa 2 8 4 15 5 7 anc c h witness15_four_hypotheses.1 (by norm_num)
    witness15_four_hypotheses.2.2.1

/-! ## §5. ⚠ THE ε-CHAIN, AND THE RESIDUAL THAT IS **NOT** DISCHARGED.

`BandedC`'s ε-chain concludes about `StateTransfer.probSuccessOfState` of the ROTATION-PROGRAM state.
§5.1 states it at the framed spec — that half is unconditional and it is a strict improvement on
`BandedC`, because its ideal subject is now the REPAIRED program (`frameStages`) and not the
swap-free ladder `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT` proves is the inverse QFT TIMES a
bit-reversal.  §5.2 states the residual and §5.3 proves why it is a residual. -/

/-- **THE IDEAL SIDE OF THE ε-CHAIN, AS A NAMED PREDICATE.**  ⚠ This is `probSuccessOfState` of the
FRAMED rotation program's state — NOT the Born ratio §4.2 discharges.  §5.3 proves the two readouts
differ; nothing in this file or the repo bridges them.

⚠ It is NOT `BandedC.IdealRotationProgramAchieves`: that predicate's subject is
`qpeStages … (exactIQFTRots (k+1))` at an ARBITRARY oracle `g`, i.e. the SWAP-FREE ladder composed
with an unframed oracle.  Here the oracle is `framedOracleGate`, which carries the bit-reversal
cascade, so the subject is the program the repo's success bound is actually about. -/
def IdealFramedRotationAchieves (a ainv r N bits k anc : Nat)
    (s : Matrix (Fin (2 ^ famWidth k bits N a ainv)) (Fin 1) ℂ) : Prop :=
  probSuccessOfState a r N (k + 1)
      (denoteSeq (famWidth k bits N a ainv) (frameStages k bits N a ainv anc).rots * s)
    ≥ κ / (Nat.log2 N : ℝ) ^ 4

/-! ### §5.1 The transfer half — unconditional. -/

/-- **THE BAND BUDGET OF THE FRAMED PROGRAM**, `BandedC.bandedCEps_is_the_stage_budget` at the framed
gate: stages 1, 2 and 4 are identical between the two specs, so the whole rotation program's operator
budget is stage 3's, `‖·‖ ≤ (k+1)·π/2^c`. -/
theorem bandedFrame_stage_budget (k bits N a ainv anc c : Nat) :
    ‖denoteSeq (famWidth k bits N a ainv) (frameStages k bits N a ainv anc).rots
        - denoteSeq (famWidth k bits N a ainv)
            (bandedFrameStages k bits N a ainv anc c).rots‖
      ≤ bandedCEps (k + 1) c :=
  BandedC.bandedCEps_is_the_stage_budget (famWidth k bits N a ainv) k (k + 1) anc c
    (framedOracleGate k bits N a ainv) (phase_le_famWidth k bits N a ainv)

/-- **★★★ THE ε-TRANSFER, AT THE FRAMED SPEC.**  `BandedC.bandedC_success_ge` instantiated at
`m := k+1`, `g := framedOracleGate`, `w := famWidth`.  Two hypotheses only: `l2norm s ≤ 1` and the
ideal-side predicate.  (`k + 1 ≤ famWidth` is `PPMSuccessFam.phase_le_famWidth`, discharged; the
divisibility and both normalisation side conditions of `StateTransfer.state_transfer_compose` are
discharged inside `BandedC`.) -/
theorem bandedFrame_success_ge (a ainv r N bits k anc c : Nat)
    (s : Matrix (Fin (2 ^ famWidth k bits N a ainv)) (Fin 1) ℂ) (hs : l2norm s ≤ 1)
    (hideal : IdealFramedRotationAchieves a ainv r N bits k anc s) :
    probSuccessOfState a r N (k + 1)
        (denoteSeq (famWidth k bits N a ainv)
          (bandedFrameStages k bits N a ainv anc c).rots * s)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 - 2 * bandedCEps (k + 1) c :=
  BandedC.bandedC_success_ge a r N (famWidth k bits N a ainv) k (k + 1) anc c
    (framedOracleGate k bits N a ainv) (phase_le_famWidth k bits N a ainv) s hs _ hideal

/-! ### §5.2 ⚠ THE RESIDUAL, NAMED PRECISELY.

`IdealFramedRotationAchieves` is NOT discharged, and the reason is NOT the two steps
`BandedC` §0.D names (stage normalisation `|(√2/2)^m / exactIQFTPhase m| = 1`, and width padding
`‖kronSq X 1‖ ≤ ‖X‖`).  Those belong to the OTHER route, through
`WholeProgramExact.probSuccessOfOp` of `shorProgramOp`.  On the FRAMED route the residual is a
single, sharper thing:

  **`StateTransfer.probSuccessOfState` and the PPM Born ratio are two different functionals of the
  same program, and the repo certifies only the second.**

Three independent mismatches, each of which alone blocks the identification:

1. **THE READOUT REGISTER FRAME.**  `probSuccessOfState` scores
   `SQIRPort.prob_partial_meas (basis_vector (2^(k+1)) x)`, whose Born marginal reads the measured
   register as the **HIGH** bits of the index — `ApproxTransfer.jointIdx h x y = x·(full/2^m) + y`
   (`Shor/ApproxTransfer.lean:67`), i.e. outcome `x` is the class `⌊j / (full/2^m)⌋ = x`.  The PPM
   lowering's phase register is the **LOW** `k+1` wires — `PPMSuccess.phaseMarg m w v` selects
   `j % 2^m = w` (`PPMSuccess.lean:334`, "LSB frame: wire `i` is index bit `i`, which is the
   `tensorHigh` convention the whole PPM lowering uses").  §5.3 exhibits an index in the low-frame
   class `1` and the high-frame class `0` simultaneously.
2. **RATIO versus SUM.**  `framedBornRatio` (and hence `frameSuccessProbN`) is a QUOTIENT: its
   denominator is the program's total Born weight over its own `cwidthN` branches
   (`PPMBorn.bornTotalPPM`).  `probSuccessOfState` is a bare sum with no denominator.  The two agree
   only where the denominator is `1`, which no theorem in the repo establishes for this program.
3. **THE BIT-REVERSED SCORE.**  `FixedBridgeProof.frameAcceptWeight_eq` (`:855`) scores
   `r_found (bitReverseVal (k+1) x)` against `phaseMarg (k+1) x`; `probSuccessOfState` scores
   `r_found x` against outcome `x`.  The reindexing `PPMSuccessFam.sum_range_bitReverseVal` is
   applied inside `FixedBridgeProof`'s own proof and is not available as an identification of the
   two functionals.

**⚠ NOTHING BELOW ASSUMES THE BRIDGE.**  `IdealFramedRotationAchieves` appears only as a hypothesis,
and no theorem's name promises it. -/

/-! ### §5.3 The register-frame mismatch, PROVED. -/

/-- The `phaseMarg` (PPM, LSB) selector, stated as the definition it is — so the comparison below is
against the real thing. -/
theorem phaseMarg_eq (d m w : Nat) (v : Fin (2 ^ d) → ℂ) :
    phaseMarg m w v = ∑ j : Fin (2 ^ d),
      (if (j : Nat) % 2 ^ m = w then Complex.normSq (v j) else 0) := rfl

/-- The `prob_partial_meas` (SQIR, MSB) selector, stated as the index it reads. -/
theorem jointIdx_val {m_dim full_dim : Nat} (h : m_dim ∣ full_dim) (x : Fin m_dim)
    (y : Fin (full_dim / m_dim)) :
    ((FormalRV.SQIRPort.ApproxTransfer.jointIdx h x y : Fin full_dim) : Nat)
      = (x : Nat) * (full_dim / m_dim) + (y : Nat) := rfl

/-- **★★★ THE TWO READOUT FRAMES ARE DIFFERENT, AT THE SMALLEST NONTRIVIAL SIZE.**  On a `2`-wire
register with a `1`-wire phase register, index `1`:

* the PPM/`phaseMarg` frame puts it in outcome class `1 % 2 = 1`;
* the `prob_partial_meas` frame puts it in outcome class `1 / (4/2) = 0`
  (`jointIdx h 0 1 = 0·2 + 1 = 1`).

So the same amplitude is scored against `r_found 1` by one functional and against `r_found 0` by the
other.  This is residual (1) of §5.2, and it is the reason `IdealFramedRotationAchieves` cannot be
read off §4.2's Born bound. -/
theorem readout_frames_differ :
    (1 : Nat) % 2 ^ 1 = 1
      ∧ ((FormalRV.SQIRPort.ApproxTransfer.jointIdx (show (2:Nat) ^ 1 ∣ 2 ^ 2 from ⟨2, rfl⟩)
            (⟨0, by norm_num⟩ : Fin (2 ^ 1)) (⟨1, by norm_num⟩ : Fin (2 ^ 2 / 2 ^ 1)) :
            Fin (2 ^ 2)) : Nat) = 1 :=
  ⟨by norm_num, rfl⟩

/-- **★★ …AND IT SEPARATES THE TWO NUMBERS, NOT ONLY THE TWO INDEX SETS.**  On the `2`-wire state
with amplitude `1` at index `1` and `0` elsewhere, the PPM marginal at outcome `0` is `0` while the
`prob_partial_meas` marginal at outcome `0` is `1`.  A negative control on any future attempt to
identify the two readouts by a scalar or a normalisation. -/
noncomputable def sepState : FormalRV.SQIRPort.QState (2 ^ 2) :=
  fun i _ => if (i : Nat) = 1 then 1 else 0

theorem phaseMarg_sepState : phaseMarg (d := 2) 1 0 (fun j => sepState j 0) = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases h : (j : Nat) % 2 ^ 1 = 0
  · rw [if_pos h]
    have h2 : (j : Nat) % 2 = 0 := by simpa using h
    have hne : (j : Nat) ≠ 1 := by omega
    show Complex.normSq (if (j : Nat) = 1 then (1 : ℂ) else 0) = 0
    rw [if_neg hne, map_zero]
  · rw [if_neg h]

theorem prob_partial_meas_sepState :
    FormalRV.SQIRPort.prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ 1) ((⟨0, by norm_num⟩ : Fin (2 ^ 1)) : Nat))
        sepState = 1 := by
  rw [FormalRV.SQIRPort.ApproxTransfer.prob_partial_meas_basis_eq sepState
    (⟨0, by norm_num⟩ : Fin (2 ^ 1)) (show (2:Nat) ^ 1 ∣ 2 ^ 2 from ⟨2, rfl⟩)]
  simp [sepState, jointIdx_val]
  rfl

theorem readout_functionals_differ :
    phaseMarg (d := 2) 1 0 (fun j => sepState j 0)
      ≠ FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ 1) ((⟨0, by norm_num⟩ : Fin (2 ^ 1)) : Nat))
          sepState := by
  rw [phaseMarg_sepState, prob_partial_meas_sepState]
  norm_num

/-! ## §6. ★★★ THE DISJOINTNESS — the finding of this round.

The discharge band (`k ≤ c`) and the PROPER-variant band (`c + 2 ≤ k + 1`) do not intersect.  This
is not a scale accident; it is arithmetic, and it holds at every `k`. -/

/-- **★★★★ THE DISCHARGE BAND CONTAINS NO PROPER VARIANT.**  `k ≤ c` forces `¬ (c + 2 ≤ k + 1)`, and
at every such `c` the banded framed spec IS `frameStages`.  So §4.2's unconditional certificate is a
certificate for the EXACT framed program, not for any banded one — and, conversely, every band at
which the object is genuinely banded is a band at which the ideal side is `IdealFramedRotationAchieves`
and is NOT discharged. -/
theorem discharge_band_excludes_properness (k bits N a ainv anc c : Nat) (h : k ≤ c) :
    ¬ (c + 2 ≤ k + 1)
      ∧ bandedFrameStages k bits N a ainv anc c = frameStages k bits N a ainv anc
      ∧ bandedCRots (k + 1) c = exactIQFTRots (k + 1) :=
  ⟨by omega, bandedFrameStages_eq_frameStages k bits N a ainv anc c h,
   BandedC.bandedCRots_eq_exact (k + 1) c (by omega)⟩

/-! ## §7. ★★★★★ THE TWO CAPSTONES.

They are TWO theorems and not one BECAUSE of §6: a single conjunction carrying both `k ≤ c` and
`c + 2 ≤ k + 1` would be VACUOUS, which is the failure mode four audits have caught in this repo. -/

/-- **★★★★★ CAPSTONE A — PARAMETRIC ∧ ANNOTATED ∧ CERTIFIED, IDEAL SIDE DISCHARGED.**

Write `S := bandedFrameStages k bits N a ainv anc c`, `G := S.prog (famWidth …)` and
`P := bandedFrameProgN k bits N a ainv anc c = stagesProgN S (famWidth …)`.  On FOUR hypotheses
(`FixedBridgeProof`'s three minimal ones plus the band condition `k ≤ c`):

1. **PARAMETRIC** — `S` is a `StageParametric.StageSpec` satisfying `StagesOK`, and `G` is
   `ExactShorPPMFixed.shorPPMOver` at the framed gate and the banded stage 3;
2. …hence `G` is well formed, by `StageParametric.prog_wf` and nothing else;
3. **ANNOTATED** — `P` is `FrameViaStages.stagesProgN` of `S`, is `wfN`, and erases to `G`'s
   embedding, so it is `G`'s annotation and not another program;
4. …and `P`'s per-branch operator IS `G`'s, at every width, outcome stream and trace;
5. `P`'s per-depth magic ledger is a closed-form `countP` over `S`'s OWN rotation sequence;
6. **CERTIFIED, WITH NO IDEAL-SIDE HYPOTHESIS** — `P`'s own Born ratio is `≥ κ/(log₂ N)⁴`, hence
   also `≥ κ/(log₂ N)⁴ − 2·bandedCEps (k+1) c`;
7. **⚠ AND THE HONEST PRICE, IN THE SAME THEOREM** — at every `c` this covers, `S` IS
   `FrameViaStages.frameStages` and the band is NOT proper.  The `−2ε` of conjunct 6 is pure slack.

⚠ Conjunct 6 is TRANSPORTED, not proved here: it is
`FrameProgN.frameSuccessProbN_ge_kappa_minimal` moved onto `P` by §2's stage-spec equality and §4's
`rfl` anchor.  The parametric layer proves no probability (`FrameViaStages` §B.2, inherited). -/
theorem bandedFrame_discharged_capstone (a ainv r N bits k anc c : Nat) (hc : k ≤ c)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    StagesOK (famWidth k bits N a ainv) (bandedFrameStages k bits N a ainv anc c)
      ∧ (bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv)
          = shorPPMOver (famWidth k bits N a ainv) k (k + 1) anc
              (framedOracleGate k bits N a ainv) (bandedCRots (k + 1) c)
      ∧ PPMProg.wf ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv))
          = true
      ∧ PPMProgN.wfN (bandedFrameProgN k bits N a ainv anc c) = true
      ∧ eraseMarks (bandedFrameProgN k bits N a ainv anc c)
          = eraseMarks
              (((bandedFrameStages k bits N a ainv anc c).prog
                (famWidth k bits N a ainv)).map ofPPMStmt)
      ∧ (∀ (d : Nat) (ω : Nat → Bool) (outs : List Bool),
          progDenoteN d ω outs (bandedFrameProgN k bits N a ainv anc c)
            = progDenote d ω outs
                ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv)))
      ∧ (∀ d : Nat, countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c)
          = ((bandedFrameStages k bits N a ainv anc c).rots).countP
              (fun r => decide ((r.angle.exp = 2 ∧ d = 2)
                ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp))))
      ∧ bandedFrameSuccessProbN a ainv r N bits k anc c
            (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
          ≥ κ / (Nat.log2 N : ℝ) ^ 4
      ∧ bandedFrameSuccessProbN a ainv r N bits k anc c
            (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
          ≥ κ / (Nat.log2 N : ℝ) ^ 4 - 2 * bandedCEps (k + 1) c
      ∧ bandedFrameStages k bits N a ainv anc c = frameStages k bits N a ainv anc
      ∧ ¬ (c + 2 ≤ k + 1) := by
  obtain ⟨hN_pos, hN, hbits, _⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  exact ⟨bandedFrameStages_ok k bits N a ainv anc c hbits hN_pos hN hN2,
    bandedFrameStages_prog k bits N a ainv anc c,
    bandedFrameStages_wf k bits N a ainv anc c hbits hN_pos hN hN2,
    wfN_bandedFrameProgN k bits N a ainv anc c hbits hN_pos hN hN2,
    eraseMarks_bandedFrameProgN k bits N a ainv anc c,
    fun d ω outs => progDenoteN_bandedFrameProgN k bits N a ainv anc c d ω outs,
    fun d => countMagicN_bandedFrameProgN k bits N a ainv anc c d,
    bandedFrame_born_ratio_ge_kappa a ainv r N bits k anc c hc h_basic_r hN2 h_inv,
    bandedFrame_born_ratio_ge_kappa_minus_eps a ainv r N bits k anc c hc h_basic_r hN2 h_inv,
    bandedFrameStages_eq_frameStages k bits N a ainv anc c hc,
    (discharge_band_excludes_properness k bits N a ainv anc c hc).1⟩

/-- **★★★★★ CAPSTONE B — PARAMETRIC ∧ ANNOTATED ∧ A GENUINE VARIANT, WITH THE ε-TRANSFER.**

At a PROPER band (`2 ≤ c`, `c + 2 ≤ k + 1`) the object is not the framed program: its stage-3 list
is not the exact ladder, and the angle its deepest kept rung needs is denoted by no single `RAngle`.
It is annotated, its ledger vanishes above the band and is positive at the band, its operator budget
against the framed ideal is `bandedCEps (k+1) c`, and — GIVEN the ideal side —
`probSuccessOfState ≥ κ/(log₂ N)⁴ − 2·bandedCEps (k+1) c`, with that bound POSITIVE once the band
clears `BandVacuity.thresholdNat`.

⚠ **CONJUNCT 8's IDEAL SIDE IS THE HYPOTHESIS `hideal`, AND IT IS NOT DISCHARGED** (§5.2).  What
this round improves over `BandedC.bandedC_variant_annotated_and_certified` is WHICH object the
hypothesis is about: `BandedC`'s subject is `qpeStages … (exactIQFTRots (k+1))` at an arbitrary
oracle — the SWAP-FREE ladder, which `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT` shows is the inverse
QFT TIMES a bit-reversal and which measures `0.25` of the ideal mass at `m = 4, N = 15`.  Here the
subject is the FRAMED program, the one `FixedBridgeProof` repaired and certifies — in the Born
functional (§4.2).  The residual is therefore no longer "the ideal object may be wrong"; it is
exactly the functional translation of §5.2. -/
theorem bandedFrame_variant_capstone (a ainv r N bits k anc c : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hc : 2 ≤ c) (hproper : c + 2 ≤ k + 1) (hL : 1 ≤ Nat.log2 N)
    (hthr : FormalRV.Descent.BandVacuity.thresholdNat (k + 1) (Nat.log2 N) ≤ 2 ^ (c + 1))
    (s : Matrix (Fin (2 ^ famWidth k bits N a ainv)) (Fin 1) ℂ) (hs : l2norm s ≤ 1)
    (hideal : IdealFramedRotationAchieves a ainv r N bits k anc s) :
    bandedCRots (k + 1) c ≠ exactIQFTRots (k + 1)
      ∧ (∀ α : RAngle, α.val ≠ Real.pi / 2 ^ (c + 2))
      ∧ PPMProg.wf ((bandedFrameStages k bits N a ainv anc c).prog (famWidth k bits N a ainv))
          = true
      ∧ PPMProgN.wfN (bandedFrameProgN k bits N a ainv anc c) = true
      ∧ (∀ d, c + 3 ≤ d → countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c) = 0)
      ∧ 0 < countMagicN ⟨c + 2⟩ (bandedFrameProgN k bits N a ainv anc c)
      ∧ ‖denoteSeq (famWidth k bits N a ainv) (frameStages k bits N a ainv anc).rots
            - denoteSeq (famWidth k bits N a ainv)
                (bandedFrameStages k bits N a ainv anc c).rots‖
          ≤ bandedCEps (k + 1) c
      ∧ probSuccessOfState a r N (k + 1)
            (denoteSeq (famWidth k bits N a ainv)
              (bandedFrameStages k bits N a ainv anc c).rots * s)
          ≥ bandedCBound (Nat.log2 N) (k + 1) c
      ∧ 0 < bandedCBound (Nat.log2 N) (k + 1) c := by
  refine ⟨BandedC.bandedCRots_ne_exact k c (by omega) hproper,
    (BandedC.bandedCRots_escapes_RAngle (k + 1) c hc (by omega)).2.2,
    bandedFrameStages_wf k bits N a ainv anc c hbits hN_pos hN hN2,
    wfN_bandedFrameProgN k bits N a ainv anc c hbits hN_pos hN hN2,
    fun d hd => bandedFrame_ledger_vanishes_above_band k bits N a ainv anc c d (by omega) hd,
    bandedFrame_ledger_nonzero_at_band k bits N a ainv anc c (by omega) (by omega),
    bandedFrame_stage_budget k bits N a ainv anc c,
    ?_,
    BandedC.bandedC_positive_of_threshold (Nat.log2 N) (k + 1) c hL (by omega) hthr⟩
  exact bandedFrame_success_ge a ainv r N bits k anc c s hs hideal

/-- **⚠ NON-VACUITY OF CAPSTONE B's ARITHMETIC — AND THE ONE HYPOTHESIS THIS CHECK DELIBERATELY DOES
NOT COVER.**  `#verify_clean` cannot see vacuity and this repo has shipped an axiom-clean capstone
whose hypotheses were jointly contradictory, so Capstone B's SIZING, BAND and THRESHOLD hypotheses
are exhibited as simultaneously satisfiable at a real, ODD modulus: `N = 15`, `bits = 5`, phase
register `m = k + 1 = 20` wires, band `c = 18`.  The band is PROPER (`18 + 2 ≤ 20`, so the object's
ladder is 20-deep against the exact ladder's 21) and the certified bound is strictly positive.

⚠ It says NOTHING about `hideal : IdealFramedRotationAchieves`, which is §5.2's residual and is
witnessed nowhere.  Note also that the zero state does not witness it vacuously: `hideal` asserts a
POSITIVE lower bound on a success probability, which the zero state's `probSuccessOfState` (`= 0`)
does not meet.  ⚠ And `l2norm s ≤ 1` is likewise not witnessed jointly with `hideal` here. -/
theorem variant_capstone_arithmetic_is_satisfiable :
    (1 : Nat) ≤ 5 ∧ 0 < 15 ∧ (15 : Nat) ≤ 2 ^ 5 ∧ 2 * 15 ≤ 2 ^ 5
      ∧ 2 ≤ 18 ∧ 18 + 2 ≤ 19 + 1
      ∧ Nat.log2 15 = 3 ∧ 1 ≤ Nat.log2 15
      ∧ FormalRV.Descent.BandVacuity.thresholdNat (19 + 1) (Nat.log2 15) ≤ 2 ^ (18 + 1)
      ∧ 0 < bandedCBound (Nat.log2 15) (19 + 1) 18
      ∧ bandedCRots (19 + 1) 18 ≠ exactIQFTRots (19 + 1) := by
  have hlog : Nat.log2 15 = 3 := rfl
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hlog, by rw [hlog]; norm_num, ?_, ?_, ?_⟩
  · rw [hlog]; norm_num [FormalRV.Descent.BandVacuity.thresholdNat]
  · rw [hlog]; exact BandedC.certified_proper_instance_at_N15.2.2.1
  · exact BandedC.bandedCRots_ne_exact 19 18 (by norm_num) (by norm_num)

/-! ## §8. THE SIGN, AND THE HONEST SCALE CAVEAT.

`BandedC`'s threshold arithmetic is reused with NOTHING re-derived.  ⚠ The caveat below is the same
one `BandedC.toy_scale_only_exact_certifies` states, sharpened by §6: at the algorithm's own toy-scale
register the CERTIFYING band and the DISCHARGE band coincide, so the only certified instance there is
the exact ladder. -/

/-- **THE THRESHOLD AT `N = 15` (`log₂ N = 3`, `m = 8`) IS BAND 17; AT RSA-2048 IT IS BAND 63.**
`BandedC.min_certifying_band_N15` / `min_certifying_band_RSA`, restated so the sign statement of this
file's capstones is inspectable next to them. -/
theorem certifying_bands :
    ((∀ c, c ≤ 16 → ¬ (0 < bandedCBound 3 8 c)) ∧ 0 < bandedCBound 3 8 17)
      ∧ ((∀ c, c ≤ 62 → ¬ (0 < bandedCBound 2048 4096 c)) ∧ 0 < bandedCBound 2048 4096 63) :=
  ⟨BandedC.min_certifying_band_N15, BandedC.min_certifying_band_RSA⟩

/-- **⚠ THE TOY-SCALE DEGENERACY, AT THE FRAME INSTANCE.**  At `N = 15` the algorithm's own phase
register is `m = 8` wires, i.e. `k = 7`.  Every band with a positive certified bound is `≥ 17`, hence
`≥ 7 = k`, hence lands in §6's discharge band — where the banded framed spec IS `frameStages`.  So at
this scale there is NO certified PROPER variant of the framed program, and Capstone B's hypotheses
cannot be met.  A theorem, not a caveat. -/
theorem toy_scale_only_the_frame_certifies (bits N' a ainv anc c : Nat)
    (h : 0 < bandedCBound 3 8 c) :
    17 ≤ c
      ∧ bandedFrameStages 7 bits N' a ainv anc c = frameStages 7 bits N' a ainv anc
      ∧ ¬ (c + 2 ≤ 7 + 1) := by
  have hc : 17 ≤ c := (BandedC.toy_scale_only_exact_certifies c h).1
  exact ⟨hc, bandedFrameStages_eq_frameStages 7 bits N' a ainv anc c (by omega), by omega⟩

/-- **★★★ THE RSA-SCALE INSTANCE — where Capstone B's arithmetic DOES bite, and Capstone A does
not.**  Phase register `m = 4096` (`k = 4095`), band `c = 63`, `log₂ N = 2048`: the certified bound
is strictly positive, the object is a PROPER variant (`63 + 2 ≤ 4096`), and `63 < 4095` so the band
is NOT in the discharge regime.  This is the exact statement of what remains open: at the only scale
where a proper banded variant certifies, the ideal side is `IdealFramedRotationAchieves` and §5.2's
residual is what stands between it and §4.2's unconditional Born bound. -/
theorem rsa_scale_proper_but_not_discharged :
    0 < bandedCBound 2048 4096 63
      ∧ 63 + 2 ≤ 4095 + 1
      ∧ ¬ (4095 ≤ 63)
      ∧ bandedCRots 4096 63 ≠ exactIQFTRots 4096 :=
  ⟨BandedC.min_certifying_band_RSA.2, by norm_num, by norm_num,
   BandedC.bandedCRots_ne_exact 4095 63 (by norm_num) (by norm_num)⟩

/-! ## §9. ⚠ THE FREE-VARIABLE DEPENDENCY CHECK — RUN, then deleted.  Verbatim outcomes.

An unlinked conjunction is the defect audits have repeatedly caught in this repo, so §7's two
capstones were falsification-tested in a scratch copy of this file before being written down.  All
four perturbations were RUN; the scratch copy is deleted.

**TEST 1 — perturb the BAND of Capstone A's certified conjunct alone.**  Conjunct 8's subject was
changed from `bandedFrameSuccessProbN a ainv r N bits k anc c` to
`bandedFrameSuccessProbN a ainv r N bits k anc (c + 1)`, leaving the rest of the theorem and the
whole proof term untouched.  Verbatim:

    (deterministic) timeout at `whnf`, maximum number of heartbeats (1600000) has been reached

  reported at the `theorem` line — a REJECTION (the elaborator cannot even reduce the substituted
  subject to the one the transported bound is about).  Noisy, so TEST 2 repeats the experiment on a
  conjunct with a small proof term.

**TEST 2 — perturb the BAND of Capstone A's `wfN` conjunct alone.**  Conjunct 4's subject was
changed from `bandedFrameProgN k bits N a ainv anc c` to `bandedFrameProgN k bits N a ainv anc
(c + 1)`.  Verbatim:

    Application type mismatch: The argument
      wfN_bandedFrameProgN k bits N a ainv anc c hbits hN_pos hN hN2
    has type
      (bandedFrameProgN k bits N a ainv anc c).wfN = true
    but is expected to have type
      (bandedFrameProgN k bits N a ainv anc (c + 1)).wfN = true

  — so the annotated conjuncts are genuinely tied to the SAME band as the certified one.

**TEST 3 — perturb the BAND of Capstone B's ε-transfer conjunct alone.**  Conjunct 8's
`(bandedFrameStages … anc c).rots` was changed to `(bandedFrameStages … anc (c + 1)).rots` while its
right-hand side stayed `bandedCBound (Nat.log2 N) (k + 1) c`.  Verbatim:

    (deterministic) timeout at `whnf`, maximum number of heartbeats (1600000) has been reached

  — REJECTED: a wider band's program does not carry a narrower band's error budget.

**TEST 4 — perturb `anc` in Capstone B's ε-transfer conjunct.  ⚠ THIS ONE STILL COMPILES, and that
is CORRECT.**  `(bandedFrameStages k bits N a ainv (anc + 1) c).rots` was substituted for
`(bandedFrameStages k bits N a ainv anc c).rots`; the file elaborated with no errors.  The reason is
structural and worth recording: `StageParametric.StageSpec.rots` is `prep ++ (oracle ++ meas)` and
`anc` occurs ONLY in stage 4 (`sweep`), so every rotation-program conjunct of Capstone B is
`anc`-independent by construction.  Recording this is part of the check: a "falsification test" that
every perturbation fails would be measuring nothing. -/

/-! ## §10. NUMERIC VALIDATION.

⚠ The frame instance itself is not `#guard`-able (`exactShorPPMFrame` is `noncomputable`), so these
run at the vanilla `bandedCStages`, where §3's bridge and §2's coincidence are the same theorems. -/

/-! **THE COINCIDENCE at the stage-spec level**, with the ADJACENT-BAND NEGATIVE CONTROL.
(`StageSpec` has no `BEq`, so the measured witness is its rotation sequence and its compiled
program — the two components §2's equality is used through.) -/
#guard (bandedCStages 3 4 0 (Gate.CCX 4 5 6) 3).rots
        == (qpeStages 3 4 0 (Gate.CCX 4 5 6) (exactIQFTRots 4)).rots
#guard (bandedCStages 3 4 0 (Gate.CCX 4 5 6) 3).prog 7
        == (qpeStages 3 4 0 (Gate.CCX 4 5 6) (exactIQFTRots 4)).prog 7
#guard (bandedCStages 3 4 0 (Gate.CCX 4 5 6) 2).rots
        != (qpeStages 3 4 0 (Gate.CCX 4 5 6) (exactIQFTRots 4)).rots

/-! **THE ANNOTATED-SPELLING BRIDGE (§3.0), MEASURED**: the annotated prefix leaves the sweep at the
same slot base as the un-annotated one, at several bands — the whole content of
`stagesProgN_bandedCStages`.  (`bandedCProgN` is `noncomputable`, so the guard is on the slot base
rather than on the two program terms.) -/
#guard [1, 2, 3, 7].map (fun c =>
        PPMProgN.cwidthN (lowerFlatNM 7 0 ((bandedCStages 3 4 0 (Gate.CCX 4 5 6) c).rots)))
      == [1, 2, 3, 7].map (fun c =>
        PPMProg.cwidth (lowerFlatN 7 0 ((bandedCStages 3 4 0 (Gate.CCX 4 5 6) c).rots)))
#guard PPMProgN.cwidthN (stagesProgN (bandedCStages 3 4 0 (Gate.CCX 4 5 6) 3) 7)
        == PPMProg.cwidth ((bandedCStages 3 4 0 (Gate.CCX 4 5 6) 3).prog 7)
#guard PPMProgN.cwidthN (stagesProgN (bandedCStages 3 4 0 (Gate.CCX 4 5 6) 1) 7)
        != PPMProgN.cwidthN (stagesProgN (bandedCStages 3 4 0 (Gate.CCX 4 5 6) 3) 7)

/-! **THE LEDGER VANISHES ABOVE THE BAND, AND THE EXACT ONE DOES NOT** — at the same depths. -/
#guard [6, 7, 8].map
        (fun d => countMagicN ⟨d⟩ (stagesProgN (bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3) 9))
      == [0, 0, 0]
#guard countMagicN ⟨5⟩ (stagesProgN (bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3) 9) != 0
#guard [6, 7, 8].map
        (fun d => countMagicN ⟨d⟩ (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10)
          (exactIQFTRots 8)) 9))
      != [0, 0, 0]

/-! **THE BAND IS A DIAL on the annotated program**, monotone and strict at one step. -/
#guard PPMProgN.wfN (stagesProgN (bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3) 9) == true
#guard magicMarkCount (stagesProgN (bandedCStages 7 8 0 (Gate.CCX 8 9 10) 3) 9)
        < magicMarkCount (stagesProgN (bandedCStages 7 8 0 (Gate.CCX 8 9 10) 7) 9)

/-! **THE DISCHARGE/PROPERNESS DISJOINTNESS is not an artefact of one `k`.** -/
#guard ([1, 2, 3, 7, 20, 63].map (fun k => decide (k ≤ k ∧ ¬ (k + 2 ≤ k + 1)))).all id

/-! ## §11. ⚠ THE LEDGER — what this file settles, and what it does not.

1. **THE OBJECT EXISTS AT BOTH ENDS.**  `bandedFrameStages` is the depth-`c` band applied to the
   REPAIRED (framed) program, parametric through `StageParametric.StageSpec`, annotated through
   `FrameViaStages.stagesProgN`, with the resource ledger, the tradeoff and the ε-budget all
   transported from `BandedC` and NOTHING generic changed.
2. **THE INSTANTIATION COST 0 NEW LEMMAS** (§0.B.1).  The whole file's genuinely new proof work is:
   ONE reusable bridge (`stagesProgN_bandedCStages`, §3.0 — the two annotated spellings agree
   because markers bind no slots), the ε-shape helper `bandedCEps_nonneg`, and SIX small lemmas that
   exist only to make §5's residual a measured fact instead of prose.
3. **★ THE IDEAL SIDE IS DISCHARGED — IN THE BORN FUNCTIONAL** (`bandedFrame_born_ratio_ge_kappa`,
   `bandedFrame_born_ratio_at_15`).  No `IdealRotation…`-style predicate appears in Capstone A.
4. **★ …AND IT IS **NOT** DISCHARGED FOR `probSuccessOfState`, AND THE OBSTRUCTION IS MEASURED**
   (§5.2, §5.3): the readout register frame (HIGH vs LOW), the missing denominator, and the
   bit-reversed score.  `readout_functionals_differ` exhibits a state on which the two readouts give
   `0` and `1`.  **This, not "two more analytic steps", is the residual on the framed route.**
5. **★ THE DISCHARGE BAND AND THE PROPER-VARIANT BAND ARE DISJOINT**
   (`discharge_band_excludes_properness`).  Capstone A therefore certifies the EXACT framed program;
   Capstone B is where a genuine band lives and its ideal side is a hypothesis.  ⚠ A single
   conjunction of the two would be VACUOUS, which is why §7 has two theorems.
6. **⚠ AT TOY SCALE THERE IS NO CERTIFIED PROPER VARIANT** (`toy_scale_only_the_frame_certifies`):
   at `N = 15` with the algorithm's own 8-wire phase register every certifying band is `≥ 17 ≥ k`.
   The only non-degenerate regime is RSA scale (`rsa_scale_proper_but_not_discharged`: band 63,
   proper against a 4095-wide ladder, positive certificate — and NOT in the discharge band).
7. **⚠ WHAT IS NOT CLAIMED**: no T-count, no Born layer over an abstract stage 4, no weld between
   §3's per-branch PPM facts and §5's rotation-program success statement, no impossibility result
   about SEQUENCES of `RAngle` rotations, and no witness for `IdealFramedRotationAchieves`.

## §12. GATES. -/

#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_eq_bandedCStages
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_rots
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_prog
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_ok
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_sweepUniform
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_wf
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_cwidth
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_magicT
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_eq_frameStages
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameStages_prog_eq_frame
#verify_clean FormalRV.Descent.BandedFrame.stagesProgN_bandedCStages
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameProgN_eq_bandedCProgN
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameProgN_eq_frameProgN
#verify_clean FormalRV.Descent.BandedFrame.eraseMarks_bandedFrameProgN
#verify_clean FormalRV.Descent.BandedFrame.progDenoteN_bandedFrameProgN
#verify_clean FormalRV.Descent.BandedFrame.wfN_bandedFrameProgN
#verify_clean FormalRV.Descent.BandedFrame.ancAmpsOfProg_bandedFrameProgN
#verify_clean FormalRV.Descent.BandedFrame.countMagicN_bandedFrameProgN
#verify_clean FormalRV.Descent.BandedFrame.magicMarkCount_bandedFrameProgN
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_ledger_vanishes_above_band
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_ledger_nonzero_at_band
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_ledger_mono
#verify_clean FormalRV.Descent.BandedFrame.framedBornRatio_at_frameProgN
#verify_clean FormalRV.Descent.BandedFrame.bandedFrameSuccessProbN_eq_frame
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_born_ratio_ge_kappa
#verify_clean FormalRV.Descent.BandedFrame.bandedCEps_nonneg
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_born_ratio_ge_kappa_minus_eps
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_born_ratio_at_15
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_stage_budget
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_success_ge
#verify_clean FormalRV.Descent.BandedFrame.phaseMarg_eq
#verify_clean FormalRV.Descent.BandedFrame.jointIdx_val
#verify_clean FormalRV.Descent.BandedFrame.readout_frames_differ
#verify_clean FormalRV.Descent.BandedFrame.phaseMarg_sepState
#verify_clean FormalRV.Descent.BandedFrame.prob_partial_meas_sepState
#verify_clean FormalRV.Descent.BandedFrame.readout_functionals_differ
#verify_clean FormalRV.Descent.BandedFrame.discharge_band_excludes_properness
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_discharged_capstone
#verify_clean FormalRV.Descent.BandedFrame.bandedFrame_variant_capstone
#verify_clean FormalRV.Descent.BandedFrame.variant_capstone_arithmetic_is_satisfiable
#verify_clean FormalRV.Descent.BandedFrame.certifying_bands
#verify_clean FormalRV.Descent.BandedFrame.toy_scale_only_the_frame_certifies
#verify_clean FormalRV.Descent.BandedFrame.rsa_scale_proper_but_not_discharged

end FormalRV.Descent.BandedFrame
