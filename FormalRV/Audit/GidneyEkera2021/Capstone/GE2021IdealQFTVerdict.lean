/-
  FormalRV.Audit.GidneyEkera2021.Capstone.GE2021IdealQFTVerdict
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE GIDNEY–EKERÅ-2021 IDEAL-QFT VERDICT: WHAT IS PROVED, WHAT IS OPEN,
  AND WHERE EXACTLY THE CHAIN STOPS BEING A THEOREM.**

  Same architecture as `FormalRV.Audit.Gidney2025.MainTheorem.gidney25_succeeds` — a factoring
  half, a probability half, a circuit column universally quantified over width and offset, bundled
  with visible arity plus non-vacuity controls.  Read the halves SEPARATELY; that separation is the
  result.

  ## ⚠⚠ THE ONE STRUCTURAL DIFFERENCE FROM G25 — AND IT IS THE FINDING

  In Gidney-2025 the CIRCUIT column was closed and the single assumption was the paper's own
  probability ANALYSIS (Ekerå-2023 Thm 1).  **Here it is inverted.**

    * the ANALYSIS column is **CLOSED**, and closed UNCONDITIONALLY at a concrete non-degenerate
      RSA instance `N = 3599 = 59·61`: `EHNoWrap` (the paper's Assumption 1) is a THEOREM there,
      all eleven side-condition bundles are THEOREMS there, and the five-conjunct measured capstone
      `EHMeasuredUnaryMultiRun.ehMul_measuredUnary_from_zero_factors_end_to_end_FULL` carries ZERO
      hypotheses at that instance (§3);
    * what is open is a **CIRCUIT IDENTIFICATION**: that the shipped ideal-QFT program's lowered
      channel is the channel the analysis was proved about.

  ⇒ So the single field of `GE2021IdealQFTAssumptions` is **NOT circuit-irrelevant**, unlike G25's.
  Saying that plainly is more useful than mislabelling it, and §6's ledger records why it cannot be
  discharged today.

  ## ⚠ WHAT THIS FILE DOES NOT CLAIM

  * It does **NOT** claim the shipped ideal-QFT program computes modular exponentiation.  It cannot:
    GE2021 `main.tex:680` mandates a stage the program does not have — *"temporarily adding the
    runways back into the main register before performing a multiply-add where that register is used
    as one of the factors"* (`\fig{temp-register-fold}` is named at `:681`, the FOLLOWING sentence;
    `:681` alone was the previous citation and does not carry the mandate) — and `ge2021Gadgets`'
    twenty-one entries
    contain no such fold (`paper_env_has_no_temp_register_fold`, §6).  Ledger row **B**.
  * It does **NOT** claim `ProgramChannelMatchesMeasuredOracle` is satisfiable.  `MeasuredOracleTarget`'s
    own header warns it may be FALSE AS LITERALLY STATED, because the shipped read stage relates to
    `P_phys`'s QFT factor TWO-SIDEDLY and `ReadIndexMap.readIndexMap` is the residual permutation.
    Ledger row **C**.  What IS proved is that the seam's TARGET predicate is inhabited
    (`seam_target_is_inhabited`) and that it is a real, falsifiable constraint
    (`seam_is_a_real_constraint`) — so the open arrow is not open for a silly reason.

  ## ⚠ NO `True` FIELDS

  `MainTheorem.lean:95-115` records that an earlier G25 revision advertised "three assumptions"
  while carrying two of them as `True`.  That vacuity is not reintroduced here:
  `GE2021IdealQFTAssumptions` has exactly ONE field and it is a real proposition about a real
  object.  Items that are not statable are named in §6's ledger, in prose, and nowhere else.

  Kernel-clean: no `sorry`, no `admit`, no `native_decide`, no new axiom; `#verify_clean` on every
  deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021JointWitness
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Capstone.GE2021IdealQFTVerdict

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (ge2021IdealQFTFullShorInst idealEnvG)
open FormalRV.Shor.Program.GE2021Paper (ge2021Gadgets)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS hnw_witness)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.GE2021JointWitness
open FormalRV.Audit.GidneyEkera2021.GE2021CapstoneBundles
open FormalRV.Audit.GidneyEkera2021.GE2021MeasuredWitness (measured_sideConditions_witness)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline (measuredUnaryPipeline)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun
  (P_meas ehMul_measuredUnary_from_zero_factors_end_to_end_FULL)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary)
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment (measFreeB)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope (idealQFTStageInst)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
  (stageComposition_ledger stageU idealIQFTBody stage_at_zero_numMults_has_no_named_gate)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT (readStageU readLadderU UHas)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics (idealQFT_program_lowers)

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §1. THE PINNED CONFIGURATION AND ITS THREE OBJECTS

    Everything analytic below lives at ONE fully concrete non-degenerate configuration — the repo's
    own `EHResourcePhysNonvacuous.witnessS` (`N = 3599 = 59·61`, `ℓ = 3`, `m = 6`, `d = 59`,
    `g = 2`, `r = 1740`) at `wEmax = 5`, `wMmax = 81`, `cm = 67`, `rest = 13`, `restDim = 253`,
    `nX = 2`, `nY = 1`, `w = 207`, `numWin = 2`, `ginv = 1800`, `y_inv_inv = 946`, `s = 8`,
    `a = 30`, `b' = 29`.

    ★ This is EXACTLY the configuration `GE2021JointWitness.joint_witness` certifies — eleven
    hypotheses simultaneously, zero carried — and `GE2021MeasuredWitness.measured_sideConditions_witness`
    certifies for the measured object.  Nothing new is chosen here, so the analytic side and the
    measured side are not being witnessed at incompatible parameters. -/

/-- The per-run Born probability of the shipped MEASURED count-optimal pipeline at the witness
    configuration — the control marginal of `c_eval (measuredUnaryPipeline …) (pureDensity (basis0 …))`
    at the canonical joint control.  This is the object the whole analysis column is about. -/
noncomputable abbrev P_meas_w : Fin (2 ^ (witnessS.ℓ + witnessS.m)) → ℝ :=
  P_meas witnessS 5 81 67 13 1800 946 measured_sideConditions_witness wYw wXw 2 1 hA_w hB_w

/-- The tracked Ekerå–Håstad deviation at the witness configuration.  `hcm` (`pad_w`) is exactly
    the hypothesis that makes `(1/2)(1/8)^8 − 8·devW` strictly positive. -/
noncomputable abbrev devW : ℝ :=
  4 * ((1 + 2 : ℕ) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wXw 2),
      ∑ yy ∈ Finset.range (2 ^ prefixW wYw 1),
        Complex.normSq (ehInput witnessS.ℓ witnessS.m xx yy))
    * (2 * (mulNumWin (67 + 13) 81 : ℝ) / 2 ^ 67))))

/-- The shipped measured pipeline at the witness, at the ONE width `fullDimM` both it and `P_phys`
    live at.  A genuine feed-forward channel — `measFreeB … = false`, §4. -/
noncomputable abbrev pipelineW : BaseCom (fullDimM witnessS 5 81 67 13) :=
  measuredUnaryPipeline witnessS 5 81 67 13 1800 946 measured_sideConditions_witness

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §2. THE COMPLETE LIST OF WHAT IS NOT PROVED

    ONE field.  Bundling it is what makes the claim auditable: a reader sees the arity, and adding
    a second would be a visible change to this structure rather than a silent one in a proof. -/

/-- **THE COMPLETE LIST OF WHAT IS NOT PROVED — one field, a real proposition.**

    `ProgramChannelMatchesMeasuredOracle` says: the shipped ideal-QFT program's lowered `BaseCom`,
    at the common width `fullDimM`, has the SAME channel on `|0…0⟩` as the shipped measured
    pipeline.  No `Gate`, no `measFree`, no probability appears in it — it is a CIRCUIT equation.

    ⚠ **Unlike G25's `hQuantum`, this field is NOT circuit-irrelevant**, and it is NOT known
    satisfiable.  See §6 rows **B** and **C**: a paper-mandated stage is missing from the program,
    and the index convention is unfixed.  The honest reading of §5's last conjunct is therefore
    *"IF the identification holds, the finished analysis transfers"* — and §6 says why that `IF` is
    not an `IS` today.

    ⚠ **NO `True` FIELDS.**  `Gidney2025.MainTheorem:95` records an earlier revision that advertised
    three assumptions while two were `True`.  Everything not statable is in §6's prose, not here. -/
structure GE2021IdealQFTAssumptions (off : Nat) : Prop where
  /-- The shipped ideal-QFT program's lowered channel at `|0…0⟩` IS the measured pipeline's. -/
  hChannelMatches :
    ProgramChannelMatchesMeasuredOracle witnessS 5 81 67 13 1800 946
      measured_sideConditions_witness off

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §3. THE ANALYSIS COLUMN, DISCHARGED — zero hypotheses

    ★ NOTHING IS RE-PROVED.  §3 is term-mode assembly of finished mathematics: the five-conjunct
    measured capstone applied at the witness, with each of its 37 flat hypotheses supplied by a
    FIELD of `GE2021JointWitness`' already-proved bundles. -/

/-- The measured five-conjunct capstone, fully applied at the witness.  **Zero hypotheses carried**
    — in particular `EHNoWrap` (the paper's sole analytic gap, Assumption 1) and `hcm` (the analytic
    pad threshold) are supplied by `hnw_witness` and `pad_w`, both THEOREMS. -/
noncomputable def measured_capstone_at_witness (P_deviant : ℝ) :=
  ehMul_measuredUnary_from_zero_factors_end_to_end_FULL witnessS 5 81 67 13 253 wYw wXw 2 1 207 2
    1800 946 8 P_deviant measured_sideConditions_witness
    sched_w.hwEmax size_w.hwMmax (EHCosetSizing.hwEM size_w) (EHCosetSizing.hb1 size_w)
    (EHCosetSizing.hnw0 size_w) (EHWindowSchedule.hnX sched_w) minv_w.hgg minv_w.hyi sched_w.hwC
    size_w.hbudget seam_w.hle (EHCosetSizing.hfit0 size_w) (EHCosetSizing.hfitAll size_w)
    size_w.hfitT sched_w.hwX sched_w.hwY sched_w.hnXeq sched_w.hnYeq size_w.hcmpos
    (weldSetting_pos_N witnessS) (EHCosetSizing.hbudget2 size_w) dimb_w.hdim dimb_w.hstc
    hA_w hB_w dimb_w.ht tgt_w.hw tgt_w.hbits tgt_w.hN2 nrm_w.hmass hnw_witness rgm_w.hs
    rgm_w.hregime pad_w.hcm 30 29 fac_w.hab fac_w.hd fac_w.hNfac

/-- **★★★★★ THE PROBABILITY HALF, WRITTEN OUT AND UNCONDITIONAL.**

    On the LITERAL measured count-optimal object at the witness: (i) the 8-run separating quantum
    success mass is at least `(1/2)(1/8)^8 − 8·devW`; (ii) that mass is STRICTLY POSITIVE;
    (iii) the expected-shots law, parametric in `P_deviant`; (iv) the REAL
    classical Ekerå–Håstad lattice recovery returns the true short discrete log on every separating
    good tuple; (v) the deterministic RSA factor extraction.

    ⚠ CITATION CORRECTED.  (iii) was previously attributed to GE2021 `main.tex:1124`.  That line is
    a LaTeX column-spec closing brace (`  }`) inside the `tbl:impact-ifp-rsa` preamble and carries no
    claim.  Nor does `main.tex` state this law anywhere: the closed form
    `E = (s+1)/((1 − P_deviant)·0.99)` is assembled from two GE2021 facts plus Ekerå's own
    post-processing bound —
      * `main.tex:1095-1096` — *"We chose to optimize the quantity s^{1.2}·t/(1 − ε) … The t/(1 − ε)
        factor is the expected runtime"*, i.e. the `1/(1 − ε)` expected-run factor, echoed at `:1076`
        (*"the spacetime volume in each run … times the expected number of runs required"*);
      * `main.tex:490` — *"Ekerå shows in [ekeraa2017pp] that the post-processing algorithm has
        probability above 99% of recovering d"*, i.e. the `0.99` factor;
      * the `s+1` good-pair collection count is Ekerå's (`ekeraa2017pp`), NOT a `main.tex` formula —
        the string `s+1` does not occur in `main.tex`, and the paper's ancillary
        `anc/estimate_costs.py` has no `shots(s)` routine either.
    The Lean statement itself is unchanged; only the attribution is.
    ⚠ The same wrong `main.tex:1124` citation still stands at
    `FormalRV/Shor/EkeraHastad/EHExpectedShots.lean:90` (outside this lane's write scope). -/
theorem probability_half_at_the_witness (P_deviant : ℝ) :
    ((1 / 2 : ℝ) * (1 / 8) ^ 8 - (8 : ℝ) * devW
        ≤ ∑ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∏ i, P_meas_w (J i))
  ∧ (0 < ∑ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∏ i, P_meas_w (J i))
  ∧ (expectedShotsFull 8 (1 - P_deviant) (99 / 100)
      = ((8 : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
  ∧ (∀ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∀ K : Fin 8 → ℕ,
      (∀ i, EHGoodPair witnessS.m witnessS.ℓ witnessS.d (J i : ℕ) (K i)) →
        ehMultiRecover witnessS.m witnessS.ℓ 8 (fun i => (J i : ℕ)) K = witnessS.d)
  ∧ ((witnessS.d + 1) + ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 30 + 1
      ∧ (witnessS.d + 1) - ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 29 + 1) :=
  measured_capstone_at_witness P_deviant

/-- **★★★★ THE FACTORING HALF NEEDS NO ASSUMPTION AT ALL** — stated without
    `GE2021IdealQFTAssumptions`, so a reader can see the assumption buys the SEAM and nothing else.

    `N = 3599` is odd, composite with both factors `> 1`, and not a power of two (the exact
    degeneracy that voided the vanilla-Shor sibling capstone); and the deterministic extraction
    recovers `61` and `59` from the short discrete log `d = 59`. -/
theorem factoring_half_is_unconditional :
    witnessS.N = 59 * 61 ∧ 1 < 59 ∧ 1 < 61
  ∧ witnessS.N % 2 = 1
  ∧ (∀ k : ℕ, witnessS.N ≠ 2 ^ k)
  ∧ (witnessS.d + 1) + ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 30 + 1
  ∧ (witnessS.d + 1) - ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 29 + 1 :=
  ⟨nd_N_composite.1, nd_N_composite.2.1, nd_N_composite.2.2, nd_N_odd, nd_N_not_pow_two,
   ge2021_factoring_at_witness.1, ge2021_factoring_at_witness.2⟩

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §4. THE CIRCUIT COLUMN — ∀ width, ∀ offset

    Copied from `gidney25_succeeds`' conjunct (3): stated universally over EVERY width and offset,
    so it never has to match any analysis witness. -/

/-- **THE SHIPPED IDEAL-QFT PROGRAM LOWERS — at every width, array environment, variable
    environment and offset.**  `toBaseCom!`'s `.getD Com.cskip` fallback therefore never fires, so
    every statement below is about a real `BaseCom` and not about `Circ.skip`. -/
theorem circuit_column_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (ge2021IdealQFTFullShorInst.toBaseCom aenv dim env off).isSome = true :=
  idealQFT_program_lowers dim aenv env off

/-- **★★★★★ THE QFT-STAGE COLUMN — at every width and offset, `0 < dim`.**

    Five facts about the SHIPPED syntax: the gadget body does NOT lower (it is a `.call`); the
    INSTANTIATED stage does, to `stageU`; that unitary is the TWO-BLOCK read, not the single
    six-wire read; and it carries a named gate in each block.  `FormalRV.…StageComposition.stageComposition_ledger`,
    hoisted so §5 can carry it. -/
theorem circuit_column_qft_stage (dim off : Nat) (hdim : 0 < dim) :
    idealIQFTBody.toBaseCom arrs dim idealEnvG off = (none : Option (BaseCom dim))
  ∧ (idealQFTStageInst.toBaseCom arrs dim idealEnvG off).bind comUnitary
      = some (stageU dim off)
  ∧ (uc_eval (stageU dim off) : Square dim)
      = uc_eval (UCom.seq (readStageU dim (off + 400) 4) (readStageU dim (off + 404) 2))
  ∧ readLadderU dim (off + 400) 4 ≠ readLadderU dim (off + 404) 0
  ∧ UHas (BaseUCom.CNOT (off + 400) (off + 403) : BaseUCom dim) (stageU dim off)
  ∧ UHas (BaseUCom.H (off + 405) : BaseUCom dim) (stageU dim off) :=
  stageComposition_ledger dim off hdim

/-- **★★★★★★ A FEED-FORWARD MEASURED `BaseCom` REALISES `P_phys` — at the witness.**

    Conjunct one: the shipped measured pipeline's control marginal IS `P_phys`
    (`EHMeasuredUnaryMultiRun.P_meas_eq_P_phys`, a SOUND same-dim weld — both objects at
    `fullDimM`).  Conjunct two: that realiser MEASURES — `measFreeB = false`, produced by the
    `Com.meas` of Gidney's shared √-release reached through seven layers of the shipped nesting.

    ⇒ This is what makes §5's open arrow worth stating rather than hopeless: the seam's TARGET is a
    predicate a real feed-forward channel already satisfies. -/
theorem measured_realiser_at_the_witness :
    RealisesPhys witnessS 5 81 67 13 253 wYw wXw 2 1 1800 946
      (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc hA_w hB_w pipelineW
  ∧ measFreeB pipelineW = false :=
  ⟨measured_channel_realises_phys witnessS 5 81 67 13 253 wYw wXw 2 1 1800 946
     measured_sideConditions_witness sched_w.hwX sched_w.hwY sched_w.hnXeq sched_w.hnYeq
     (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc hA_w hB_w,
   measuredUnaryPipeline_not_measFree witnessS 5 81 67 13 1800 946
     measured_sideConditions_witness (by decide) (EHCosetSizing.hnw0 size_w)
     (EHWindowSchedule.hnX sched_w)⟩

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §5. ★★★★★★ THE VERDICT THEOREM -/

/-- **★★★★★★ GIDNEY–EKERÅ-2021, IDEAL-QFT COLUMN: THE VERDICT.**

    Under the ONE named assumption — and nothing else — all of the following hold jointly.

      (1) **FACTORING HALF, UNCONDITIONAL.**  `N = 3599 = 59·61` is a genuine non-degenerate RSA
          instance and the deterministic Ekerå–Håstad extraction recovers `61` and `59`.
      (2) **PROBABILITY HALF, UNCONDITIONAL.**  The five-conjunct measured capstone at the witness:
          a strictly positive 8-run separating mass floor on the LITERAL measured object, the
          expected-shots law, the real lattice recovery, the RSA extraction.
      (3) **CIRCUIT COLUMN, ∀ width / ∀ env / ∀ offset.**  The shipped ideal-QFT program lowers
          everywhere; and its QFT stage's unitary is the two-block read, with a named gate in each
          block.
      (4) **A FEED-FORWARD MEASURED CHANNEL REALISES `P_phys`** — and it measures.
      (5) **AND THE OPEN ARROW, CONSUMED.**  Given the assumption, the shipped program's OWN lowered
          channel inherits the separating mass floor at the witness.

    ★ Conjuncts (1)–(4) do not mention the assumption; §6's controls state each of them without it.
    Conjunct (5) is the only place `A` is used, and `capstone_depends_on_the_seam` records that
    dependence in the kernel rather than in a comment.

    ⇒ Read the halves separately.  **That separation is the result** — and here it says: the
    ANALYSIS is finished and the CIRCUIT IDENTIFICATION is not, the exact inverse of Gidney-2025. -/
theorem ge2021_idealQFT_succeeds (off : Nat) (P_deviant : ℝ) (A : GE2021IdealQFTAssumptions off) :
    -- (1) the factoring half — unconditional
    (witnessS.N = 59 * 61 ∧ 1 < 59 ∧ 1 < 61
      ∧ witnessS.N % 2 = 1
      ∧ (∀ k : ℕ, witnessS.N ≠ 2 ^ k)
      ∧ (witnessS.d + 1) + ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 30 + 1
      ∧ (witnessS.d + 1) - ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 29 + 1)
    -- (2) the probability half — the finished measured capstone, zero hypotheses
  ∧ (((1 / 2 : ℝ) * (1 / 8) ^ 8 - (8 : ℝ) * devW
        ≤ ∑ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∏ i, P_meas_w (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∏ i, P_meas_w (J i))
      ∧ (expectedShotsFull 8 (1 - P_deviant) (99 / 100)
          = ((8 : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∀ K : Fin 8 → ℕ,
          (∀ i, EHGoodPair witnessS.m witnessS.ℓ witnessS.d (J i : ℕ) (K i)) →
            ehMultiRecover witnessS.m witnessS.ℓ 8 (fun i => (J i : ℕ)) K = witnessS.d)
      ∧ ((witnessS.d + 1) + ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt = 2 * 30 + 1
          ∧ (witnessS.d + 1) - ((witnessS.d + 1) * (witnessS.d + 1) - witnessS.N).sqrt
              = 2 * 29 + 1))
    -- (3) the circuit column — ∀ width, ∀ environment, ∀ offset
  ∧ (∀ (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (o : Nat),
        (ge2021IdealQFTFullShorInst.toBaseCom aenv dim env o).isSome = true)
  ∧ (∀ (dim o : Nat), 0 < dim →
        idealIQFTBody.toBaseCom arrs dim idealEnvG o = (none : Option (BaseCom dim))
      ∧ (idealQFTStageInst.toBaseCom arrs dim idealEnvG o).bind comUnitary
          = some (stageU dim o)
      ∧ (uc_eval (stageU dim o) : Square dim)
          = uc_eval (UCom.seq (readStageU dim (o + 400) 4) (readStageU dim (o + 404) 2))
      ∧ readLadderU dim (o + 400) 4 ≠ readLadderU dim (o + 404) 0
      ∧ UHas (BaseUCom.CNOT (o + 400) (o + 403) : BaseUCom dim) (stageU dim o)
      ∧ UHas (BaseUCom.H (o + 405) : BaseUCom dim) (stageU dim o))
    -- (4) a feed-forward MEASURED channel realises `P_phys`, and it measures
  ∧ (RealisesPhys witnessS 5 81 67 13 253 wYw wXw 2 1 1800 946
        (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc hA_w hB_w pipelineW
      ∧ measFreeB pipelineW = false)
    -- (5) THE OPEN ARROW, CONSUMED: the shipped program's own channel inherits the mass floor
  ∧ (∃ c : BaseCom (fullDimM witnessS 5 81 67 13),
        ge2021IdealQFTFullShorInst.toBaseCom arrs (fullDimM witnessS 5 81 67 13) idealEnvG off
          = some c
      ∧ ((1 / 2 : ℝ) * (1 / 8) ^ 8 - (8 : ℝ) * devW
          ≤ ∑ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∏ i,
              physMarginalOf witnessS 5 81 67 13 wYw wXw 2 1 hA_w hB_w c (J i))) := by
  refine ⟨factoring_half_is_unconditional, probability_half_at_the_witness P_deviant,
    circuit_column_lowers, circuit_column_qft_stage, measured_realiser_at_the_witness, ?_⟩
  obtain ⟨c, hc, hR⟩ := programLowering_realises_phys_of_channel_matches witnessS 5 81 67 13 253
    wYw wXw 2 1 1800 946 measured_sideConditions_witness sched_w.hwX sched_w.hwY sched_w.hnXeq
    sched_w.hnYeq (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc
    hA_w hB_w off A.hChannelMatches
  exact ⟨c, hc, realiser_inherits_the_separating_mass_floor witnessS 5 81 67 13 253 wYw wXw 2 1
    1800 946 (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc hA_w hB_w
    8 devW (ge2021_bundled_massFloor witnessS 5 81 67 13 253 wYw wXw 2 1 207 2 1800 946 8 30 29
      hnw_witness sched_w size_w dimb_w seam_w minv_w tgt_w nrm_w pad_w rgm_w fac_w) c hR⟩

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §6. ★★ NON-VACUITY — the assumption is not doing the work

    The danger with a theorem of this shape is that the assumption silently carries the conclusion.
    It does not, and §6 makes that checkable. -/

/-- ★★★ **AND THE PROBABILITY HALF HAS THE PAPER'S OWN SHAPE, NOT A FREE PARAMETER.**

    The floor `(1/2)(1/8)^8 − 8·devW` is not an abstract constant: every ingredient is one of the
    analysis column's OWN carried obligations, each DISCHARGED at the witness rather than assumed.

      * `EHNoWrap witnessS` — GE2021's Assumption 1, and it is TIGHT: `984 ≤ 1740` where `1740` is
        the TRUE multiplicative order of `2` mod `3599` (Lucas certificate) and equals `λ(3599)`,
        the maximum available.  No slack.
      * the multi-run register regime `m + 2s + 2 ≤ s·ℓ` at `s = 8` — an EQUALITY, `24 ≤ 24`, so
        `8` is the LEAST admissible run count at `(ℓ,m) = (3,6)`.
      * `N` odd and not a power of two — the degeneracy that voided the sibling capstone.

    ⇒ the bound is Ekerå–Håstad's own, instantiated, not a parameter chosen to make it true. -/
theorem probability_half_has_the_papers_shape :
    EHNoWrap witnessS
  ∧ (2 ^ (witnessS.ℓ + witnessS.m) + 2 ^ witnessS.ℓ * witnessS.d = 984 ∧ witnessS.r = 1740)
  ∧ (witnessS.m + 2 * 8 + 2 ≤ 8 * witnessS.ℓ)
  ∧ witnessS.N % 2 = 1
  ∧ (∀ k : ℕ, witnessS.N ≠ 2 ^ k) :=
  ⟨hnw_witness, nd_noWrap_tight, rgm_w.hregime, nd_N_odd, nd_N_not_pow_two⟩

/-- ★★★★ **AND THE FLOOR IS STRICTLY POSITIVE — not `0 ≤ p`.**  Stated alone, without the
    assumption, because a mass floor that could be `≤ 0` would be free.  This is the conjunct `hcm`
    (`pad_w`, TIGHT: at `cm = 66` it reads `9·2^63 < 8·2^63` and is FALSE) exists to make strict. -/
theorem probability_half_is_a_positive_floor :
    0 < ∑ J ∈ sepGoodTuples witnessS.m witnessS.ℓ 8 witnessS.d, ∏ i, P_meas_w (J i) :=
  (probability_half_at_the_witness 0).2.1

/-- ⚠★★★★★ **THE SEAM IS A REAL, FALSIFIABLE CONSTRAINT.**  Under the analysis column's OWN
    conjunct (ii), every realiser of `P_phys` puts nonzero mass on some good control.  So a channel
    that put no mass there would REFUTE the seam: it is not satisfied by an arbitrary `BaseCom`,
    and `GE2021IdealQFTAssumptions` is not a free lunch. -/
theorem seam_is_a_real_constraint
    (C : BaseCom (fullDimM witnessS 5 81 67 13))
    (hC : RealisesPhys witnessS 5 81 67 13 253 wYw wXw 2 1 1800 946
      (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc hA_w hB_w C) :
    ∃ x : Fin (2 ^ (witnessS.ℓ + witnessS.m)),
      physMarginalOf witnessS 5 81 67 13 wYw wXw 2 1 hA_w hB_w C x ≠ 0 :=
  realisesPhys_is_a_real_constraint witnessS 5 81 67 13 253 wYw wXw 2 1 1800 946
    (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc hA_w hB_w 8 rgm_w.hs
    (ge2021_bundled_massPos witnessS 5 81 67 13 253 wYw wXw 2 1 207 2 1800 946 8 30 29
      hnw_witness sched_w size_w dimb_w seam_w minv_w tgt_w nrm_w pad_w rgm_w fac_w) C hC

/-- ★★★★ **THE SEAM'S TARGET PREDICATE IS INHABITED.**  `RealisesPhys` is satisfied by a concrete
    object — the shipped measured pipeline.  So the open arrow is *"is the PROGRAM one of these?"*,
    not *"does any such thing exist?"*.

    ⚠ This is NOT a satisfiability proof for `ProgramChannelMatchesMeasuredOracle`.  See row **C**. -/
theorem seam_target_is_inhabited :
    ∃ C : BaseCom (fullDimM witnessS 5 81 67 13),
      RealisesPhys witnessS 5 81 67 13 253 wYw wXw 2 1 1800 946
        (EHCosetSizing.hb1 size_w) (EHCosetSizing.hbudget2 size_w) dimb_w.hstc hA_w hB_w C
      ∧ measFreeB C = false :=
  ⟨pipelineW, measured_realiser_at_the_witness⟩

/-- ⚠ **Stated as a theorem so it cannot be skimmed past**: conjunct (5) is conditional.  Its
    conclusion depends on the field `hChannelMatches`, and this records that dependence in the
    kernel rather than in a comment.  (`Gidney2025.Capstone.capstone_depends_on_the_quantum_arrow`'s
    idiom.) -/
theorem capstone_depends_on_the_seam (off : Nat) (A : GE2021IdealQFTAssumptions off) :
    ProgramChannelMatchesMeasuredOracle witnessS 5 81 67 13 1800 946
      measured_sideConditions_witness off :=
  A.hChannelMatches

/-- ⚠ **CONTROL — the circuit column's `UHas` conjuncts have CONTENT.**  At `numMults = 0` the
    stage instantiates to `.skip`, lowers to `Com.cskip`, and its unitary is `SKIP` — which carries
    NEITHER named gate.  So conjunct (3)'s two `UHas` claims are not true of every stage. -/
theorem circuit_column_control_fires (dim off : Nat) :
    ¬ UHas (BaseUCom.H (off + 405) : BaseUCom dim) (BaseUCom.SKIP : BaseUCom dim)
  ∧ ¬ UHas (BaseUCom.CNOT (off + 404) (off + 405) : BaseUCom dim)
      (BaseUCom.SKIP : BaseUCom dim) :=
  stage_at_zero_numMults_has_no_named_gate dim off

/-- ⚠★★★★★ **THE PAPER-MANDATED STAGE IS ABSENT — the anchor for ledger row B.**

    GE2021 `main.tex:680-681` — the mandate is `:680`, the figure reference is `:681`: *"This issue
    is partially solved by temporarily adding the runways back into the main register before
    performing a multiply-add where that register is used as one of the factors (instead of the
    target).  This temporarily reduces each runway to a single carry qubit (see
    `\fig{temp-register-fold}`)."*

    `ge2021Gadgets` has TWENTY-ONE entries and here they are, by name.  None of them is that fold:
    `gRunwayAdd` is the carry-runway ADDER (piece-wise Cuccaro across runway-separated blocks),
    which is the OTHER runway optimisation — the one the paper introduces two paragraphs earlier.

    ⇒ Stated as an enumeration rather than a `¬ ∃` over names, because a name-based negative would
    be refutable by a rename while an enumeration is refutable only by an actual edit. -/
theorem paper_env_has_no_temp_register_fold :
    ge2021Gadgets.length = 21
  ∧ ge2021Gadgets.map (·.name)
      = ["gLaAt", "gRunwayAdd", "gLaRunwayAt", "gMultiplyAdd", "gMultiplication", "gModExp",
         "gLaRwAt", "gMultiplyAddRw", "gMultiplicationRw", "gModExpRw", "gLaAtLoaded",
         "gMultiplyAddLoaded", "gMultiplicationLoaded", "gLaRwAtLoaded", "gMultiplyAddRwLoaded",
         "gMultiplicationRwLoaded", "gExpWindowPrep", "gExpWindowRead", "gExpWindowMeasure",
         "gModExpRwLoaded", "gModExpLoaded"] :=
  ⟨rfl, rfl⟩

/-- ⚠★★★★★★ **…AND THE ENUMERATION ABOVE COVERS ONLY 21 OF THE 129 GADGETS THE IDEAL PROGRAM CAN
    REACH.**  Strengthening added 2026-08-11 by audit.

    `paper_env_has_no_temp_register_fold` enumerates `ge2021Gadgets`, but the ideal-QFT program runs
    on `GE2021IdealQFT.idealEnv = ge2021IdealQFTGadgets ++ GE2021Paper.env`, which is **129**
    gadgets.  So that theorem, alone, does not establish the ledger's row-**B** claim about the
    object actually executed — a fold could have lived in either of the other two layers.

    The layering is exact: `129 = 104 (gidneyGadgets) + 21 (ge2021Gadgets) + 4 (ideal layer)`, and
    the ideal layer's four names are enumerated here.  Together with
    `paper_env_has_no_temp_register_fold` this pins 25 of the 129 by `rfl`.

    ⚠ For the remaining 104 shared-library gadgets the evidence is a NAME SWEEP, recorded rather
    than claimed as proof: filtering all 129 names for `old` / `educe` / `bsorb` yields exactly
    `["contigReduceGate", "modNReduceFlag"]` — the Gidney-2025 contiguous reduce gate
    (`GidneyPrograms.lean:1016`) and the mod-`N` reduce flag (`:1154`).  Neither is the temporary
    runway fold: neither takes a runway separation or piece count, and neither is invoked by
    `gLaRwAtLoaded`.  That filter is not `rfl`-reducible (`String.splitOn` does not reduce
    definitionally), which is why it is evidence and not a conjunct. -/
theorem ideal_env_layers_and_the_fold_is_in_none_of_them :
    FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.length = 129
  ∧ FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.length = 104
  ∧ FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.length = 21
  ∧ FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.map (·.name)
      = ["gIdealIQFTRead", "gIdealIQFT", "gExpAllMeasure", "gModExpIdealLoaded"] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §7. ⚠ THE OPEN-ARROW LEDGER — read this before quoting §5

    The verdict theorem is honest about ONE assumption because that is the only one on ITS path.
    The arrows that remain in the wider ideal-QFT column are recorded here so the ledger is in one
    place rather than spread across docstrings.  (`Gidney2025.Capstone.lean:249`'s idiom.)

| # | open arrow | why it is not proved here | who should close it |
|---|---|---|---|
| A | the shipped program's lowered channel = the measured pipeline's channel (`ProgramChannelMatchesMeasuredOracle`) | a CIRCUIT IDENTIFICATION, not analysis. Everything downstream of it is CLOSED (`ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`), and the target predicate is inhabited (`seam_target_is_inhabited`) and falsifiable (`seam_is_a_real_constraint`) | carried as the ONE field of `GE2021IdealQFTAssumptions`; blocked in practice by **B** and **C** |
| B | ⚠ the program computes MODULAR EXPONENTIATION | **NOT CLAIMABLE, and this is a defect in the PROGRAM, not a missing proof.** GE2021 `main.tex:680` mandates the temporary runway fold into the main register before that register is used as a multiply-add FACTOR; `ge2021Gadgets`' twenty-one entries contain no such stage (`paper_env_has_no_temp_register_fold`). A circuit missing a paper-mandated stage cannot be *identified* with the paper's circuit — so **A is not merely unproved at present, it is not expected to hold as literally stated until the program is fixed** | fix the PROGRAM: add the `temp-register-fold` gadget, then re-aim **A** |
| C | the INDEX CONVENTION of the seam | `PhysFactorScope` §4c and `ReadIsTwoRegQFT` record that the shipped read stage relates to `P_phys`'s QFT factor TWO-SIDEDLY (`stage = BR_perblock ∘ (liftedTwoRegQFT ∘ flatControlBitReverse) ∘ BR_joint`), and `ReadIndexMap.readIndexMap` is exactly the residual permutation, non-identity whenever `2 ≤ a ∨ 2 ≤ b`. So the true seam is plausibly `physMarginalOf … C ∘ readIndexMap = P_phys`. **A** is stated un-permuted DELIBERATELY so the choice is visible | FIX THE SPEC FIRST — decide the convention against `.recycle_design/validate_idealqft_reference_unitary.py`, then restate **A** |
| D | the ANALYSIS column | ✅ **CLOSED, and unconditionally.** `EHNoWrap` (Assumption 1) is a THEOREM at `N = 3599` and TIGHT (`984 ≤ 1740`, the true order); all eleven bundles hold jointly (`GE2021JointWitness.joint_witness`, zero hypotheses); the five-conjunct measured capstone carries none (`probability_half_at_the_witness`) | — |

    ★ **D is closed and A is open** — the exact inverse of Gidney-2025, where the circuit column was
    closed and the paper's analysis was the assumption.  Neither **B** nor **C** is a defect found in
    GE2021: **B** is a defect in THIS repository's program, and **C** is an unfixed convention in
    this repository's spec.

    ## ⚠ WHERE THE CHAIN IS AND IS NOT JOINED

      * **analysis → factors**: JOINED and UNCONDITIONAL, conjuncts (1) and (2).
      * **a measured CHANNEL → `P_phys`**: JOINED, conjunct (4) — and the realiser MEASURES, so
        "feed-forward" was never the obstruction.
      * **the shipped program → a `BaseCom`**: JOINED at every width, conjunct (3).
      * **the shipped program's QFT STAGE → the two-block read**: JOINED at every width, conjunct (3).
      * ⚠ **the shipped program's WHOLE channel → the measured pipeline's**: OPEN, row **A**, and
        blocked by rows **B** and **C**.
      * ⚠ **the shipped program → modular exponentiation**: NOT CLAIMED, row **B**.

    ⇒ That is the honest verdict on the GE2021 ideal-QFT column. -/

/-! ## §8. Verifier gate -/

#verify_clean probability_half_at_the_witness
#verify_clean factoring_half_is_unconditional
#verify_clean circuit_column_lowers
#verify_clean circuit_column_qft_stage
#verify_clean measured_realiser_at_the_witness
#verify_clean ge2021_idealQFT_succeeds
#verify_clean probability_half_has_the_papers_shape
#verify_clean probability_half_is_a_positive_floor
#verify_clean seam_is_a_real_constraint
#verify_clean seam_target_is_inhabited
#verify_clean capstone_depends_on_the_seam
#verify_clean circuit_column_control_fires
#verify_clean paper_env_has_no_temp_register_fold

end FormalRV.Audit.GidneyEkera2021.Capstone.GE2021IdealQFTVerdict

#verify_clean
  FormalRV.Audit.GidneyEkera2021.Capstone.GE2021IdealQFTVerdict.ideal_env_layers_and_the_fold_is_in_none_of_them
