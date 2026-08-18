/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE RESIDUE `ProgramChannelMatchesMeasuredOracle`, DECOMPOSED — AND ITS STATEMENT
  REPAIRED.**

  `MeasuredOracleTarget` reduced the whole refactor to ONE circuit-identification obligation:
  the shipped ideal-QFT program's lowered `BaseCom` has the same CHANNEL at `|0…0⟩` as
  `measuredUnaryPipeline`.  This module attacks that obligation factor by factor, and reports
  per factor.  Two things come out of it, one negative and one positive.

  ## ⚠★★★★★★ THE NEGATIVE RESULT — THE STATED OBLIGATION IS THE WRONG SHAPE

  `measuredUnaryPipeline` has **THREE** factors (`EHMeasuredUnaryPipeline.lean:162`):

      Com.useq (Com.useq (Com.embedU init) oracle) (Com.embedU U_post)

  and its LAST factor is a `Com.embedU`, hence measurement-free (`pipeline_last_factor_is_measFree`).
  The shipped program is an **EIGHT**-stage nest (`StageNest.ideal_program_is_the_nest`) whose last
  TWO stages are readouts — `gExpAllMeasure` and the accumulator `forRange … Circ.mz`.  §1 groups
  the eight stages into four blocks and proves the arity fact as two theorems:

  * `pipeline_last_factor_is_measFree`  — the pipeline ends in a unitary;
  * `readBlock_lowering_is_not_measFree` — the program ends in a measurement.

  ⇒ The program's channel is the pipeline's channel *followed by a Z-basis readout*.  Since
  `measuredUnaryPipeline_channel` proves the pipeline's output at `|0…0⟩` is a **PURE** density
  `pureDensity (colReindex … (phiTwin …))` (rank ≤ 1), the literal obligation DEMANDS that a
  measurement block output a rank-≤1 state.  §2 states exactly that as a theorem
  (`channel_match_forces_a_pure_readout`): it is not a refutation — a rank-1 output is possible if
  the pre-readout state is already a computational-basis eigenstate of every measured wire — but it
  is a very strong constraint that nobody has any reason to expect, and it is invisible in the
  obligation as written.  **This is the "FIX THE SPEC BEFORE PROVING" step for this seam.**

  ## ★★★★★★ THE POSITIVE RESULT — THE REPAIRED OBLIGATION, WEAKER AND SUFFICIENT

  `physMarginalOf` reads only the DIAGONAL of the channel output (`partialMeasDensity`,
  `MeasuredQPE.lean:74`, sums `ρ_{jj}` over one control block).  A trailing Z-basis readout on those
  very wires leaves that diagonal alone.  So the seam does not need matrix equality.  §3 defines

      ProgramMarginalMatchesMeasuredOracle   -- `physMarginalOf … c = physMarginalOf … pipeline`

  and proves BOTH halves of the improvement:

  * `channel_match_implies_marginal_match`               — it is strictly weaker than the stated one;
  * `programLowering_realises_phys_of_marginal_matches`  — and it still delivers
    `ProgramLoweringRealisesPhys`, i.e. the whole refactor.

  ⇒ The live residue is now the MARGINAL equation, not the channel equation.

  ## THE FACTOR LEDGER — where each pipeline factor stands

  | pipeline factor | program stages | status |
  |---|---|---|
  | `init` = `dataScratchPrepRecast ; dataWireRouteGateAtMul ; expPlacementPrepAtMul` | (1)(2) coset preps, (3) `hadamards`, (4) `X ctrl` | ★ the `expPlacementPrepAtMul` SUB-FACTOR IS IDENTIFIED — §4, on the SHIPPED INSTANTIATED STAGE (`shipped_hadamard_stage_is_the_exponent_placement_factor`), residue = the wire map `off + 400 = eBaseDefaultVMul …`.  The coset-prep and wire-route sub-factors are open. |
  | oracle = `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary` | (5) `gModExpIdealLoaded` | ⚠ LARGE OPEN IDENTIFICATION — §6 maps it exactly. |
  | `U_post` = `swapGateVMul ; flatControlBitReverse ; liftedTwoRegQFT` | (6) `gIdealIQFT` | ⚠ partial — §5.  Direction MATCHES (`twoRegQFT` is per-block INVERSE QFT); the residue is wire PERMUTATIONS plus the unmatched `swapGateVMul`. |
  | — none — | (7) `gExpAllMeasure`, (8) accumulator readout | ⚠ NO COUNTERPART (§1). |

  ## ⚠ AND THE PARAMETER-POINT WARNING, SAID ONCE AND LOUDLY

  `ge2021IdealQFTFullShorInst` is instantiated at ONE variable environment, `idealEnvG`
  (`= GE2021Paper.fullEnvG`, the toy environment: `wExp = 2`, `numMults = 3`, `nA = 4`), whereas
  `measuredUnaryPipeline S wEmax wMmax cm rest …` is parametric.  `StageComposition.stageU` pins the
  program's two control blocks at widths **4** and **2**; `U_post`'s are `prefixW wX nX = S.ℓ + S.m`
  and `prefixW wY nY = S.ℓ`, which at the repo witness `witnessS` are **9** and **3**.  So
  `ProgramChannelMatchesMeasuredOracle` (and its repaired sibling) can only ever be asked at the
  parameter tuple whose widths coincide with the toy environment's; it is NOT a `∀ S, …` statement
  and must not be quoted as one.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.HadamardChannel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open GExpr Circ
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT
  (ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst idealEnv idealEnvG)
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment (measFreeB)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope (seq_lower_inv)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget
  (fullDimM physMarginalOf RealisesPhys ProgramLoweringRealisesPhys
   ProgramChannelMatchesMeasuredOracle realisesPhys_congr_channel measured_channel_realises_phys)
open FormalRV.Shor.MeasuredQPE (pureDensity)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
  (measuredUnaryPipeline measuredUnaryPipeline_channel)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (U_post phiTwin fullDim_eq_Bdim)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel
  (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary foldInPlaceMeasuredUnary)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW widthsOf numWindows concatWidths mixedScheduleV mixedInvScheduleV)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (expPlacementPrepAtMul)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT liftedTwoRegQFT)
open FormalRV.SQIRPort (map_qubits IQFT bit_reversal_swaps)
open FormalRV.Framework (uc_eval_ID_eq_one uc_eval_SKIP_eq_one uc_eval_seq)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)
open FormalRV.Shor.ProgramAdapters.GE2021CosetBodies (hadamardsBody)
open FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel
  (hadamardsBody_c_equiv_npar lowering_is_not_empty subject_is_the_frozen_gadget)

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE ARITY MAP — THREE PIPELINE FACTORS AGAINST FOUR PROGRAM BLOCKS.

Both sides are ANCHORED by `rfl` against the shipped objects, so nothing here is a transcription
that could drift. -/

/-! ### §1a. The pipeline side -/

/-- ⚠★★★★★ **THE PIPELINE IS THREE FACTORS, AND THE MIDDLE ONE IS THE NAMED ORACLE.**

Stated existentially in the two `Com.embedU` slots so the ORACLE factor is pinned by name
(`ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary`) rather than by shape.  If the pipeline
were re-associated or a factor inserted, this `rfl` would fail. -/
theorem pipeline_is_three_factors (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    ∃ initU : BaseUCom (fullDimM S wEmax wMmax cm rest),
      measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params
        = Com.useq (Com.useq (Com.embedU initU)
            (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
              (fullDimM S wEmax wMmax cm rest) wEmax wMmax (cm + rest) S.N
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
            (Com.embedU (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax)
              (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
              (numWindows S.ℓ wEmax) (2 * (cm + rest)))) :=
  ⟨_, rfl⟩

/-- **★★★★★ THE PIPELINE'S LAST FACTOR IS MEASUREMENT-FREE.**  It is a `Com.embedU`, so
`measFreeB` is `true` by computation, at every parameter setting.  Half of the arity fact. -/
theorem pipeline_last_factor_is_measFree (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) :
    measFreeB (Com.embedU (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax)
        (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
        (2 * (cm + rest)))
      : BaseCom (fullDimM S wEmax wMmax cm rest)) = true := rfl

/-! ### §1b. The program side — eight stages grouped into four blocks -/

/-- Block I — everything before the modexp: the two coset/runway preparations, the exponent
Hadamards, and the control hold.  Program stages (1)–(4).  Written as a continuation transformer
because `⨾` is `infixr:25`, so a leading stage is a PREFIX and not a subterm. -/
def prepBlock (rest : Circ) : Circ :=
  Circ.call "cosetPrepFromZero"
      [var "bits", var "cm", var "N", var "Ninv", lit 1, var "pBase", var "accBase", var "addBase"] MapExpr.idM
  ⨾ Circ.call "cosetPrepFromZero"
      [var "bits", var "cm", var "N", var "Ninv", lit 0, var "wBase", var "accBase", var "addBase"] MapExpr.idM
  ⨾ Circ.call "hadamards" [var "expWire", mul (var "numMults") (var "wExp")] MapExpr.idM
  ⨾ Circ.X (var "ctrl")
  ⨾ rest

/-- Block IV — the two READOUT stages: the exponent register read and the accumulator read.
Program stages (7)–(8).

⚠ **THIS BLOCK HAS NO COUNTERPART IN `measuredUnaryPipeline`.**  That is the arity mismatch §1
exists to record. -/
def readBlock : Circ :=
  Circ.call "gExpAllMeasure" [var "wExp", var "expWire", var "recBase", var "numMults"] MapExpr.idM
  ⨾ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.readoutStage

/-- ★★★★★ **THE PROGRAM IS FOUR BLOCKS** — `prep ⨾ modexp ⨾ idealIQFT ⨾ readout`, by `rfl` against
the shipped `ge2021IdealQFTFullShor`.  The middle two blocks are the single stages that face the
pipeline's oracle and `U_post`; blocks I and IV are the ones that do not line up. -/
theorem program_is_four_blocks :
    ge2021IdealQFTFullShor
      = prepBlock (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.idealModExp
          ⨾ Circ.call "gIdealIQFT" [var "wExp", var "expWire", var "numMults", var "nA"] MapExpr.idM
          ⨾ readBlock) := rfl

/-- The read block AS THE SHIPPED PROGRAM INSTANTIATES IT.  `Circ.instantiate` spends one fuel unit
per `.seq` NESTING level, and the block sits six levels down from `60000`, hence `59994` — the same
discipline `PhysFactorScope.expReadStageInst` uses at `59993` for its single stage. -/
noncomputable def readBlockInst : Circ :=
  Circ.instantiate idealEnv arrs 59994 idealEnvG readBlock

/-- ⚠★★★★★ **THE ANCHOR (V5).**  `readBlockInst` is literally the seventh `.seq` factor of the
shipped instantiation — fuel included.  A wrong fuel, or a drifted block, fails this `rfl`. -/
theorem idealQFTInst_reaches_the_read_block :
    ∃ p1 p2 p3 p4 p5 p6 : Circ,
      ge2021IdealQFTFullShorInst
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq p5
            (Circ.seq p6 readBlockInst))))) :=
  ⟨_, _, _, _, _, _, rfl⟩

/-- **★★★★★ THE PROGRAM'S LAST BLOCK MEASURES.**  `.map measFreeB = some false` is ONE equation
saying BOTH that the block lowers (so this is not a statement about `Com.cskip`, V1) and that its
channel carries a `Com.meas`.  The other half of the arity fact. -/
theorem readBlock_lowering_is_not_measFree (dim off : Nat) :
    ((readBlockInst.toBaseCom arrs dim idealEnvG off).map measFreeB) = some false := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.pipeline_is_three_factors
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.pipeline_last_factor_is_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.program_is_four_blocks
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.idealQFTInst_reaches_the_read_block
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.readBlock_lowering_is_not_measFree

/-! ## §2. ⚠★★★★★★ WHAT THE STATED OBLIGATION ACTUALLY DEMANDS — a MEASUREMENT block must output a
PURE state. -/

/-- The pipeline's channel at `|0…0⟩` is PURE — a thin restatement of `measuredUnaryPipeline_channel`
in the `∃ φ` form §2 consumes.  ⚠ The content is entirely upstream; this is a repackaging. -/
theorem pipeline_channel_at_zero_is_pure (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    ∃ φ : Matrix (Fin (2 ^ fullDimM S wEmax wMmax cm rest)) (Fin 1) ℂ,
      BaseCom.c_eval (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
          (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))
        = pureDensity φ :=
  ⟨_, measuredUnaryPipeline_channel S wEmax wMmax cm rest ginv y_inv_inv params⟩

/-- ★★★★★★ **THE SPEC DEFECT, AS A THEOREM.**

If `ProgramChannelMatchesMeasuredOracle` holds, then the program's READ BLOCK — six `.seq` peels
down, the block §1 proves carries a `Com.meas` — maps some density to a **PURE** density.

⚠ READ THIS EXACTLY.  It is NOT a refutation: a measurement channel does output a rank-≤1 state
when its input is already a computational-basis eigenstate of every wire it measures.  What it is
is the hidden cost of the obligation as literally written, made visible: matrix equality forces the
whole exponent + accumulator readout to be deterministic, which is not what Shor's algorithm does
and not what `P_phys`'s spread over `goodOutcomes` describes.  §3 removes the demand.

⚠ AND THE STATEMENT IS PINNED, NOT EXISTENTIAL-IN-THE-INPUT.  A version reading only
`∃ σ φ, c_eval y σ = pureDensity φ` would be VACUOUS — `σ = 0`, `φ = 0` satisfies it for every `y`.
The density here is the SHIPPED PREFIX's image of `|0…0⟩`, and conjunct (iii) pins the six prefix
factors to the shipped program's own lowering, so nothing is free but `φ`. -/
theorem channel_match_forces_a_pure_readout (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv off : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hmatch : ProgramChannelMatchesMeasuredOracle S wEmax wMmax cm rest ginv y_inv_inv params off) :
    ∃ (x1 x2 x3 x4 x5 x6 y : BaseCom (fullDimM S wEmax wMmax cm rest))
      (φ : Matrix (Fin (2 ^ fullDimM S wEmax wMmax cm rest)) (Fin 1) ℂ),
      readBlockInst.toBaseCom arrs (fullDimM S wEmax wMmax cm rest) idealEnvG off = some y
      ∧ measFreeB y = false
      ∧ ge2021IdealQFTFullShorInst.toBaseCom arrs (fullDimM S wEmax wMmax cm rest) idealEnvG off
          = some (Com.useq x1 (Com.useq x2 (Com.useq x3 (Com.useq x4 (Com.useq x5
              (Com.useq x6 y))))))
      ∧ BaseCom.c_eval y (BaseCom.c_eval x6 (BaseCom.c_eval x5 (BaseCom.c_eval x4
            (BaseCom.c_eval x3 (BaseCom.c_eval x2 (BaseCom.c_eval x1
              (pureDensity (basis0 (fullDimM S wEmax wMmax cm rest)))))))))
          = pureDensity φ := by
  obtain ⟨φ, hpure⟩ := pipeline_channel_at_zero_is_pure S wEmax wMmax cm rest ginv y_inv_inv params
  obtain ⟨c, hc, hch⟩ := hmatch
  obtain ⟨p1, p2, p3, p4, p5, p6, hchain⟩ := idealQFTInst_reaches_the_read_block
  rw [hchain] at hc
  obtain ⟨x1, t1, h1, ht1, rfl⟩ := seq_lower_inv hc
  obtain ⟨x2, t2, h2, ht2, rfl⟩ := seq_lower_inv ht1
  obtain ⟨x3, t3, h3, ht3, rfl⟩ := seq_lower_inv ht2
  obtain ⟨x4, t4, h4, ht4, rfl⟩ := seq_lower_inv ht3
  obtain ⟨x5, t5, h5, ht5, rfl⟩ := seq_lower_inv ht4
  obtain ⟨x6, y, h6, hy, rfl⟩ := seq_lower_inv ht5
  have hmf : measFreeB y = false := by
    have := readBlock_lowering_is_not_measFree (fullDimM S wEmax wMmax cm rest) off
    rw [hy] at this
    simpa using this
  refine ⟨x1, x2, x3, x4, x5, x6, y, φ, hy, hmf, by rw [hchain]; exact hc, ?_⟩
  rw [← hpure]
  exact hch

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.pipeline_channel_at_zero_is_pure
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.channel_match_forces_a_pure_readout

/-! ## §3. ★★★★★★ THE REPAIRED OBLIGATION — weaker, and still sufficient. -/

/-- **THE REPAIRED RESIDUE.**  The program's lowering and the shipped measured pipeline agree on the
CONTROL MARGINAL at `|0…0⟩` — not on the full channel matrix.

⚠ Why this is the right object and the channel equation is not: `physMarginalOf` is
`partialMeasDensity`, which reads ONLY diagonal entries of the density (`MeasuredQPE.lean:74`), and
`P_phys` is a real-valued distribution.  The program's extra readout block (§1) is a Z-basis
measurement on exactly those control wires; it cannot change that diagonal, but it does destroy the
coherences the channel equation constrains.  Weakening here is not a concession — it is aiming at
what `RealisesPhys` actually asks. -/
def ProgramMarginalMatchesMeasuredOracle (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) (off : Nat) :
    Prop :=
  ∃ c : BaseCom (fullDimM S wEmax wMmax cm rest),
      ge2021IdealQFTFullShorInst.toBaseCom arrs (fullDimM S wEmax wMmax cm rest) idealEnvG off
        = some c
    ∧ physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB c
      = physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB
          (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)

/-- ★★★★★ **THE REPAIR IS WEAKER.**  The stated channel obligation implies the marginal one, so
nothing is lost by aiming at the marginal — every route to the channel equation is still a route to
the seam.

⚠ "STRICTLY weaker" is NOT proved here: that would need two channels agreeing on the marginal and
differing as matrices at this very `c`.  §2 is the reason to expect strictness, not a proof of it. -/
theorem channel_match_implies_marginal_match (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv : Nat) (wY wX : ℕ → ℕ) (nX nY off : Nat)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hmatch : ProgramChannelMatchesMeasuredOracle S wEmax wMmax cm rest ginv y_inv_inv params off) :
    ProgramMarginalMatchesMeasuredOracle S wEmax wMmax cm rest ginv y_inv_inv wY wX nX nY hA hB
      params off := by
  obtain ⟨c, hc, hch⟩ := hmatch
  refine ⟨c, hc, ?_⟩
  funext x
  unfold physMarginalOf
  rw [hch]
  rfl

/-- ★★★★★★ **DELIVERABLE — THE REPAIRED OBLIGATION STILL LANDS THE WHOLE REFACTOR.**

`ProgramMarginalMatchesMeasuredOracle` ⟹ `ProgramLoweringRealisesPhys`, i.e. the shipped ideal-QFT
program's lowering realises `P_phys`, with every analytic ingredient downstream already closed
(`ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`).

⚠ This theorem does NOT claim its hypothesis.  It replaces `programLowering_realises_phys_of_channel_matches`'s
hypothesis by a strictly weaker one — and §2 is the reason that matters. -/
theorem programLowering_realises_phys_of_marginal_matches (S : EHWeldSetting)
    (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) (off : Nat)
    (hmatch : ProgramMarginalMatchesMeasuredOracle S wEmax wMmax cm rest ginv y_inv_inv
      wY wX nX nY hA hB params off) :
    ProgramLoweringRealisesPhys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
      hbudget2 hstc hA hB off := by
  obtain ⟨c, hc, hmarg⟩ := hmatch
  refine ⟨c, hc, ?_⟩
  show physMarginalOf S wEmax wMmax cm rest wY wX nX nY hA hB c = _
  rw [hmarg]
  exact measured_channel_realises_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
    params hwX hwY hnXeq hnYeq hb1 hbudget2 hstc hA hB

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.channel_match_implies_marginal_match
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.programLowering_realises_phys_of_marginal_matches

/-! ## §4. ★★★★★★ FACTOR (1), SUB-FACTOR (c) — THE EXPONENT-HADAMARD PLACEMENT, **IDENTIFIED**.

`init = ehTwoBaseAtMulInitGateWithScratch` is `UCom.seq dataScratchPrepRecast (UCom.seq
dataWireRouteGateAtMul expPlacementPrepAtMul)` (`EHMulFromZeroCapstone.lean:341-376`).  Its THIRD
sub-factor is literally `map_qubits (eBase + ·) (npar_H Le)` — a Hadamard column on the exponent
register.  The program's stage (3) is `Circ.call "hadamards" [expWire, numMults·wExp]`, and
`HadamardChannel.hadamardsBody_c_equiv_npar` already puts the shipped gadget's lowering at `npar` of
Hadamards.  §4 closes the gap between them, at every `dim`, `aenv`, `env`, `off`.

This is the ONE factor of the seam that is fully identified. -/

/-- `map_qubits` composes.  Proved locally rather than imported: `CFS.map_qubits_comp` sits behind a
heavy cross-track import, and this is a four-constructor induction. -/
theorem map_qubits_comp_here {U : Nat → Type} {d0 d1 d2 : Nat} (g h : Nat → Nat)
    (c : UCom U d0) :
    (map_qubits g (map_qubits h c : UCom U d1) : UCom U d2)
      = (map_qubits (fun q => g (h q)) c : UCom U d2) := by
  induction c with
  | seq a b iha ihb =>
      show UCom.seq (map_qubits g (map_qubits h a)) (map_qubits g (map_qubits h b)) = _
      rw [iha, ihb]
      rfl
  | app1 u n => rfl
  | app2 u m n => rfl
  | app3 u m n p => rfl

/-- ⚠★★★★★ **THE SEED IS WHY THIS IS A MATRIX STATEMENT AND NOT A SYNTACTIC ONE.**

`BaseUCom.npar 0 g = SKIP = ID 0` (`QuantumGate.lean:135-138`), and `map_qubits f` sends that seed to
`ID (f 0)` — a DIFFERENT term whenever `f 0 ≠ 0`.  So relabelling a Hadamard column is NOT a term
identity; it is an identity of `uc_eval`s, and it needs `f 0 < dim'` (otherwise `pad_u` gives the
ZERO matrix, not the identity, and the statement is false).  That fit condition is genuine and is
carried all the way to §4's headline. -/
theorem uc_eval_map_qubits_hcolumn {dim dim' : Nat} (n : Nat) (f w : Nat → Nat)
    (hf0 : f 0 < dim') (hd' : 0 < dim') :
    (uc_eval (map_qubits f (BaseUCom.npar n (fun k => BaseUCom.H (w k)) : BaseUCom dim)
        : BaseUCom dim') : Square dim')
      = uc_eval (BaseUCom.npar n (fun k => BaseUCom.H (f (w k))) : BaseUCom dim') := by
  induction n with
  | zero =>
      show (uc_eval (BaseUCom.ID (f 0) : BaseUCom dim') : Square dim')
        = uc_eval (BaseUCom.SKIP : BaseUCom dim')
      rw [uc_eval_ID_eq_one hf0, uc_eval_SKIP_eq_one hd']
  | succ n ih =>
      show (uc_eval (UCom.seq (map_qubits f (BaseUCom.npar n (fun k => BaseUCom.H (w k))))
          (map_qubits f (BaseUCom.H (w n))) : BaseUCom dim') : Square dim') = _
      rw [uc_eval_seq, ih]
      rfl

/-- ★ **THE PIPELINE'S EXPONENT PLACEMENT IS A HADAMARD COLUMN AT `eBaseDefaultVMul`.**

`expPlacementPrepAtMul` is `map_qubits (eBase + ·) (npar_H Le)` (`EHMulInitPrep.lean:119-122`);
this names the wires it acts on, transported to any ambient width by the identity relabelling the
pipeline uses everywhere. -/
theorem uc_eval_expPlacementPrep_transported (wEmax wMmax bits Le dim : Nat)
    (hb : eBaseDefaultVMul wEmax wMmax bits < dim) :
    (uc_eval (map_qubits (fun q => q) (expPlacementPrepAtMul wEmax wMmax bits Le) : BaseUCom dim)
        : Square dim)
      = uc_eval (BaseUCom.npar Le
          (fun k => BaseUCom.H (eBaseDefaultVMul wEmax wMmax bits + k)) : BaseUCom dim) := by
  have hcomp : (map_qubits (fun q => q) (expPlacementPrepAtMul wEmax wMmax bits Le) : BaseUCom dim)
      = (map_qubits (fun q => eBaseDefaultVMul wEmax wMmax bits + q)
          (BaseUCom.npar Le (fun k => BaseUCom.H k) : BaseUCom Le) : BaseUCom dim) :=
    map_qubits_comp_here (fun q => q) (fun q => eBaseDefaultVMul wEmax wMmax bits + q) _
  rw [hcomp]
  exact uc_eval_map_qubits_hcolumn Le (fun q => eBaseDefaultVMul wEmax wMmax bits + q)
    (fun k => k) (by omega) (by omega)

/-- Two `Com.embedU`s with the same matrix have the same channel. -/
theorem c_equiv_embedU_of_uc_eval_eq {dim : Nat} (u v : BaseUCom dim)
    (h : (uc_eval u : Square dim) = uc_eval v) :
    BaseCom.c_equiv (Com.embedU u) (Com.embedU v) := by
  show BaseCom.c_eval (Com.embedU u) = BaseCom.c_eval (Com.embedU v)
  funext ρ
  show (uc_eval u : Square dim) * ρ * (uc_eval u).conjTranspose
    = (uc_eval v : Square dim) * ρ * (uc_eval v).conjTranspose
  rw [h]

/-- ★★★★★★ **DELIVERABLE — THE SHIPPED `hadamards` STAGE **IS** THE PIPELINE'S EXPONENT-PLACEMENT
FACTOR.**

The program's Hadamard sweep lowers to a `BaseCom` that is `c_equiv` to the pipeline's
`expPlacementPrepAtMul`, transported to the same width.

FIT CONDITIONS, all four genuine and all four falsifiable:
* `hbase` — the sweep's base expression does not depend on the loop variable (true at every call
  site, where it is a plain `.var`);
* `hLe`  — the sweep's height is the pipeline's exponent-register width `Le`;
* `hfit` — the sweep's absolute base wire `off + base` is the pipeline's `eBaseDefaultVMul`;
* `hb`   — that base wire is inside the register (`uc_eval` is the ZERO matrix on an ill-typed
  leaf, so a version without this would be `0 = 0` on the seed).

⚠ ANTI-VACUITY.  At `Le = 0` the identified factor is the IDENTITY MATRIX
(`hadamard_factor_is_degenerate_at_zero_width`), so §4's headline is empty there; at `Le = 3` the
sweep emits three genuine `Com.embedU (BaseUCom.H …)` leaves — a NAMED gate, not a `≠ cskip` shape
(`hadamard_factor_is_not_empty`). -/
theorem hadamards_stage_is_the_exponent_placement_factor (dim : Nat)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (baseE nE : GExpr) (base : Nat)
    (wEmax wMmax bits Le : Nat)
    (hbase : ∀ k, baseE.eval (("i", k) :: env) aenv = base)
    (hLe : nE.eval env aenv = Le)
    (hfit : off + base = eBaseDefaultVMul wEmax wMmax bits)
    (hb : eBaseDefaultVMul wEmax wMmax bits < dim) :
    ∃ C : BaseCom dim,
      (hadamardsBody baseE nE).toBaseCom aenv dim env off = some C
      ∧ BaseCom.c_equiv C (Com.embedU
          (map_qubits (fun q => q) (expPlacementPrepAtMul wEmax wMmax bits Le)
            : BaseUCom dim)) := by
  obtain ⟨C, hC, hequiv⟩ :=
    hadamardsBody_c_equiv_npar dim (by omega) aenv env off baseE nE base hbase
  refine ⟨C, hC, ?_⟩
  have hfun : (fun k => BaseUCom.H (off + (base + k)) : Nat → BaseUCom dim)
      = fun k => BaseUCom.H (eBaseDefaultVMul wEmax wMmax bits + k) := by
    funext k
    rw [show off + (base + k) = eBaseDefaultVMul wEmax wMmax bits + k by omega]
  rw [hLe, hfun] at hequiv
  exact BaseCom.c_equiv_trans hequiv
    (c_equiv_embedU_of_uc_eval_eq _ _
      (uc_eval_expPlacementPrep_transported wEmax wMmax bits Le dim hb).symm)

/-- ⚠★★★★★ **THE DEGENERACY CONTROL (V2), AND IT FIRES.**  At `Le = 0` the identified factor is the
IDENTITY MATRIX, so §4's headline says nothing there.  Quote it only with `0 < Le`. -/
theorem hadamard_factor_is_degenerate_at_zero_width (wEmax wMmax bits dim : Nat)
    (hb : eBaseDefaultVMul wEmax wMmax bits < dim) :
    (uc_eval (map_qubits (fun q => q) (expPlacementPrepAtMul wEmax wMmax bits 0) : BaseUCom dim)
        : Square dim) = 1 := by
  rw [uc_eval_expPlacementPrep_transported wEmax wMmax bits 0 dim hb]
  exact uc_eval_SKIP_eq_one (by omega)

/-- ⚠★★★ **…AND IT IS NOT EMPTY AT A REAL WIDTH.**  Three genuine `Com.embedU (BaseUCom.H …)`
leaves — a NAMED gate, not a `≠ cskip` shape.  Restated from `HadamardChannel.lowering_is_not_empty`
so §4's non-degeneracy is visible at the point of use. -/
theorem hadamard_factor_is_not_empty (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (hadamardsBody (.lit 5) (.lit 3)).toBaseCom aenv dim env 0
      = some (Com.useq (Com.useq (Com.useq Com.cskip
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 0))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 1))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 2)))))) :=
  lowering_is_not_empty dim aenv env

/-- Stage (3) AS THE SHIPPED PROGRAM INSTANTIATES IT.  Three `.seq` levels down from `60000`. -/
noncomputable def hadamardStageInst : Circ :=
  Circ.instantiate idealEnv arrs 59997 idealEnvG
    (Circ.call "hadamards" [var "expWire", mul (var "numMults") (var "wExp")] MapExpr.idM)

/-- ⚠★★★★★ **THE ANCHOR (V5) — the subject is the SHIPPED gadget, the SHIPPED call site, AND the
SHIPPED INSTANTIATION.**  Four checked facts, so §4's headline cannot be about a lookalike:

(i)   the library body §4 reasons about IS `gidneyGadgets.find "hadamards"`;
(ii)  the program's stage (3) is a call to that name, at the exponent register, height
      `numMults · wExp`;
(iii) `hadamardStageInst` really is the third `.seq` factor of the shipped instantiation, fuel
      included.

⚠ AND THE STEP THAT WOULD OTHERWISE BE MISSING.  `Circ.instantiate` UNROLLS `forRange` into a
`foldl` of `.seq`s seeded at `.skip` (`GateLang.lean:1183-1188`), so the instantiated stage is NOT
itself a `hadamardsBody` — a naive "(iv) the stage IS the body" conjunct is FALSE.  What IS true, and
is what §4 needs, is that the two LOWER TO THE SAME `BaseCom`:
`hadamardStage_lowering_is_the_body_lowering`.  Both routes left-fold from `Com.cskip` over the same
range, at the same wires. -/
theorem hadamard_factor_subject_is_shipped :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "hadamards").map (·.body))
        = some (hadamardsBody (.var "base") (.var "n"))
    ∧ (∃ p1 p2 tail : Circ,
        ge2021IdealQFTFullShor
          = Circ.seq p1 (Circ.seq p2 (Circ.seq
              (Circ.call "hadamards" [var "expWire", mul (var "numMults") (var "wExp")] MapExpr.idM) tail)))
    ∧ (∃ p1 p2 tail : Circ,
        ge2021IdealQFTFullShorInst
          = Circ.seq p1 (Circ.seq p2 (Circ.seq hadamardStageInst tail))) :=
  ⟨subject_is_the_frozen_gadget, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩

/-- ★★★★★★ **THE SHIPPED INSTANTIATED STAGE (3) AND THE GADGET BODY LOWER TO THE SAME `BaseCom`.**

This is the bridge that makes §4's headline a statement about the SHIPPED PROGRAM rather than about
a library gadget in isolation: `instantiate`'s `forRange` unrolling and `toBaseCom`'s `forRange` arm
produce the identical left fold from `Com.cskip`.  At every `dim` and every `off`, by `rfl`. -/
theorem hadamardStage_lowering_is_the_body_lowering (dim off : Nat) :
    hadamardStageInst.toBaseCom arrs dim idealEnvG off
      = (hadamardsBody (var "expWire") (mul (var "numMults") (var "wExp"))).toBaseCom
          arrs dim idealEnvG off := rfl

/-- ★★★★★★ **THE CAPSTONE OF §4 — ON THE SHIPPED PROGRAM'S OWN STAGE (3).**

The shipped instantiated stage (3) lowers, and its channel IS the pipeline's exponent-placement
factor `expPlacementPrepAtMul` at exponent width `numMults · wExp = 6`, transported to `dim`.

⚠ THE FIT CONDITION IS THE WIRE MAP, AND IT IS THE ONLY THING LEFT IN THIS FACTOR:
`off + 400 = eBaseDefaultVMul wEmax wMmax bits` — the program's exponent register base (`expWire`
= 400 in `idealEnvG`) must land on the pipeline's `eBaseDefaultVMul`.  That is a genuine constraint
on `off`, not a free choice, and it is exactly the wire-map obligation §5 and §6 also need.  ⚠ And
the width `6` is `idealEnvG`'s, so this instance inherits the module header's parameter-point
warning. -/
theorem shipped_hadamard_stage_is_the_exponent_placement_factor (dim off wEmax wMmax bits : Nat)
    (hfit : off + 400 = eBaseDefaultVMul wEmax wMmax bits)
    (hb : eBaseDefaultVMul wEmax wMmax bits < dim) :
    ∃ C : BaseCom dim,
      hadamardStageInst.toBaseCom arrs dim idealEnvG off = some C
      ∧ BaseCom.c_equiv C (Com.embedU
          (map_qubits (fun q => q) (expPlacementPrepAtMul wEmax wMmax bits 6)
            : BaseUCom dim)) := by
  rw [hadamardStage_lowering_is_the_body_lowering]
  exact hadamards_stage_is_the_exponent_placement_factor dim arrs idealEnvG off
    (var "expWire") (mul (var "numMults") (var "wExp")) 400 wEmax wMmax bits 6
    (fun _ => rfl) rfl hfit hb

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.map_qubits_comp_here
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.uc_eval_map_qubits_hcolumn
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.uc_eval_expPlacementPrep_transported
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.c_equiv_embedU_of_uc_eval_eq
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.hadamards_stage_is_the_exponent_placement_factor
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.hadamard_factor_is_degenerate_at_zero_width
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.hadamard_factor_is_not_empty
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.hadamard_factor_subject_is_shipped
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.hadamardStage_lowering_is_the_body_lowering
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.shipped_hadamard_stage_is_the_exponent_placement_factor

/-! ## §5. ⚠★★★★★ FACTOR (3) — `U_post` AGAINST THE PROGRAM'S IDEAL IQFT STAGE.

Both sides are now KNOWN objects, so the residue can be stated exactly rather than guessed at.

**PROGRAM SIDE** (`StageComposition.stageU_is_the_two_block_read`, `rfl`-anchored to the shipped
stage): at `idealEnvG` the stage lowers to `readStageU dim (off+400) 4 ⨾ readStageU dim (off+404) 2`
— TWO PER-BLOCK reads.  `ReadIsTwoRegQFT.readStage_is_conjugated_countdown_of_R1` plus
`MirrorConjugation.mirror_is_bitReversal_conjugation` (unconditional) give each block as
`BR_block ∘ countdown_block ∘ BR_block`.

**PIPELINE SIDE**: `U_post = swapGateVMul ; flatControlBitReverse a b t ; liftedTwoRegQFT a b t`
with `a = prefixW wX nX`, `b = prefixW wY nY`, `t = eBaseDefaultVMul …`, `scratch = 2(cm+rest)`.

THREE residues, each named as a theorem below where it is checkable:

1. ★ **THE DIRECTION AGREES.**  `twoRegQFT_is_two_inverse_QFTs` — despite the name, `twoRegQFT a b`
   is `IQFT_a` on the low block then `IQFT_b` on the high block.  So the pipeline's "QFT" factor is
   an INVERSE QFT per block, exactly like the program's `real_QFTinv_layer.countdown`.  ⚠ This
   RETIRES a plausible-looking mismatch: nobody should "repair" either side for direction.
2. ⚠ **THE BIT REVERSAL IS JOINT ON ONE SIDE AND PER-BLOCK ON THE OTHER.**
   `flatControlBitReverse_is_the_joint_bit_reversal` — the pipeline reverses the WHOLE `a + b` wire
   window in one `bit_reversal_swaps (a+b)`; the program's `mirrorWire gb W` conjugation reverses
   each block SEPARATELY.  Joint reversal on `a+b` wires maps block A onto the TOP `a` wires, so
   the two differ by a block EXCHANGE as well as by the per-block reversal
   (`ReadIndexMap.readIndexMap` is that residual permutation).
3. ⚠ **`U_post` CARRIES A LEADING BAND SWAP THE PROGRAM DOES NOT.**  `swapGateVMul` (the coset band
   swap, `EHGrayBennettMeasuredDensity.lean:101-115`) is the pipeline's first post-oracle factor.
   The program has no such stage: it absorbs the register alternation into its READOUT index,
   `pBase + (numMults % 2)·(wBase − pBase)` (`QFTSwap.readoutStage`).  ⇒ a real, locatable
   difference, and one that lives in the block §1 already flagged as unmatched.

⇒ RESIDUE FOR FACTOR (3): a pure WIRE-PERMUTATION equation plus the band swap.  No angle, no
amplitude, no analysis.  It is stated as `QFTFactorMatches` and is OPEN. -/

/-- ★★★★★ **THE PIPELINE'S "QFT" IS TWO PER-BLOCK INVERSE QFTs.**  `rfl` against
`TwoRegisterQFT.twoRegQFT`.  This is the fact that stops a reader from "repairing" a direction
mismatch that is not there. -/
theorem twoRegQFT_is_two_inverse_QFTs (a b : Nat) :
    twoRegQFT a b
      = UCom.seq (map_qubits (fun q => q) (IQFT a) : BaseUCom (a + b))
          (map_qubits (fun q => a + q) (IQFT b)) := rfl

/-- ⚠★★★★★ **THE PIPELINE'S BIT REVERSAL IS JOINT, NOT PER-BLOCK.**  One
`bit_reversal_swaps (a + b)` over the whole control window — against the program's two independent
`mirrorWire` conjugations.  This is residue (2). -/
theorem flatControlBitReverse_is_the_joint_bit_reversal (a b t : Nat) :
    flatControlBitReverse a b t
      = map_qubits (fun q => q) (bit_reversal_swaps (a + b) : BaseUCom (a + b)) := rfl

/-- **THE FACTOR-(3) OBLIGATION, NAMED.**  The program's stage-(5) unitary equals the pipeline's
post-oracle QFT half, at the same width.

⚠ OPEN.  Stated with `U_post`'s QFT half only (the `swapGateVMul` factor is deliberately NOT folded
in, so residue (3) stays visible).  ⚠ And note the parameter-point warning in the module header: the
left side's block widths are pinned at `4` and `2` by `idealEnvG`, so `a` and `b` are not free. -/
def QFTFactorMatches (dim off a b t : Nat) : Prop :=
  (uc_eval (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageU dim off)
      : Square dim)
    = uc_eval (map_qubits (fun q => q)
        (UCom.seq (flatControlBitReverse a b t) (liftedTwoRegQFT a b t)) : BaseUCom dim)

/-- ⚠★★★★★ **THE WIDTH OBSTRUCTION TO `QFTFactorMatches`, AS ARITHMETIC.**  The program's control
blocks are `4` and `2` wide (`StageComposition.stageU` pins the cell bases `off+400`/`off+404`);
`U_post`'s are `S.ℓ + S.m` and `S.ℓ`, which at the repo's own witness `witnessS` (`ℓ = 3`, `m = 6`)
are `9` and `3`.  So the two objects are NOT at the same parameter point, and `QFTFactorMatches`
cannot be asked at `witnessS` without re-instantiating the program at a matching `VarEnv`. -/
theorem qft_factor_widths_disagree_at_the_repo_witness :
    witnessS.ℓ + witnessS.m = 9 ∧ witnessS.ℓ = 3
    ∧ witnessS.ℓ + witnessS.m ≠ 4 ∧ witnessS.ℓ ≠ 2 := by
  have hl : witnessS.ℓ = 3 := rfl
  have hm : witnessS.m = 6 := rfl
  exact ⟨by omega, hl, by omega, by omega⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.twoRegQFT_is_two_inverse_QFTs
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.flatControlBitReverse_is_the_joint_bit_reversal
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.qft_factor_widths_disagree_at_the_repo_witness

/-! ## §6. ⚠★★★★★★ FACTOR (2) — THE MODEXP.  **A LARGE OPEN IDENTIFICATION, QUANTIFIED.**

Said plainly: this is NOT close.  Both sides are seven-level folds with the same top-level SHAPE,
and they disagree at every leaf.  §6 anchors both trees so the disagreement is checkable, and names
the obligation.  It deliberately produces no hypothesis-laden theorem that would look like progress.

**PROGRAM SIDE — five gadget levels below stage (4)**, each `rfl`-anchored through `idealEnv.find`
by `program_modexp_gadget_chain`:

    gModExpIdealLoaded       = forRange m ∈ [0, numMults).  gMultiplicationRwLoaded (eWin := m)
    gMultiplicationRwLoaded  = gMultiplyAddRwLoaded(pass 0) ⨾ gMultiplyAddRwLoaded(pass 1)
    gMultiplyAddRwLoaded     = forRange k ∈ [0, numWin).   gLaRwAtLoaded (src/tgt by parity of m+pass)
    gLaRwAtLoaded            = copyWindowTo(exp win) ⨾ copyWindowTo(mul win)
                               ⨾ gLaRunwayAt ⨾ copyWindowTo⁻¹ ⨾ copyWindowTo⁻¹
    gLaRunwayAt              = unaryQROMSegCoh ⨾ gRunwayAdd ⨾ ge2021Unlookup

  — 8 named gadgets, 3 distinct leaves.

**AUDIT SIDE — seven levels**, anchored by `audit_oracle_is_the_rung_fold`:

    ehTwoBase…MeasuredUnary  = foldInPlaceMeasuredUnary at t = nY + nX rungs,
                               widths `concatWidths wY wX nY`,
                               bases `mixedScheduleV g y_inv …` / `mixedInvScheduleV ginv y_inv_inv …`
    foldInPlaceMeasuredUnary = foldl over List.range t of ehWindowInPlaceReducedAtMulMeasuredUnary
    ehWindowInPlace…         = passMeasuredUnary(fwd) ⨾ accYSwap ⨾ passMeasuredUnary(inv)
    passMeasuredUnary        = foldl over List.range numWin of expWindowStepOfAtMulMeasuredUnary
    expWindowStep…           = copy-in ⨾ copy-in ⨾ measuredLookupAddUnary ⨾ copy-back ⨾ copy-back
    measuredLookupAddUnary   = self-clean unary read ⨾ cuccaroAdder ⨾ sharedWordRelease

  — 6 named combinators, 3 distinct leaves.

## THE EXACT MISMATCHES — five of them, all structural

1. **RUNG SCHEDULE.**  Program: `numMults` uniform rungs, ONE base sequence, carried entirely in the
   table data `arrs` at slice index `(2m + pass)·numWin + k`.  Audit: `nY + nX` rungs split
   TWO-BASE — `mixedScheduleV g y_inv wC nY` is `y_inv^(2^prefix)` for `k < nY` and
   `g^(2^(prefix − prefix nY))` above.  ⇒ the Ekerå–Håstad two-base structure is DATA on the program
   side and SYNTAX on the audit side.  Reconciling them is a table-content obligation, not a
   circuit-shape one, and no such bridge exists.
2. **REGISTER ALTERNATION.**  Program: a RELABELLING — src/tgt chosen by `(m + pass) % 2`, with the
   accumulated parity absorbed at readout (`pBase + (numMults % 2)·(wBase − pBase)`).  Audit: a
   PHYSICAL `accYSwap` between the forward and inverse pass of every rung.  These differ by a
   trailing `SWAP^t`; the program pays for it in the readout index, the audit in the circuit.
3. **ADDRESS LAYOUT.**  Program: a PER-WINDOW address zone, stride
   `2(wExp+wMul) + 2^⌈(wExp+wMul)/2⌉ + 2^⌊(wExp+wMul)/2⌋` from `addrZone`, i.e. a SELECT-SWAP split
   sized for two table halves.  Audit (`measuredUnaryPipeline`): a SINGLE address block at
   `q_start = 1 + 2(wEmax + wMmax)` with the interleaved odd `augendIdx` / even `addendIdx` Cuccaro
   layout and a unary AND-ladder.  ⚠ The program's select-swap-shaped zone is the SHAPE of
   `Oracle/MeasuredPC/EHMeasuredUnaryPC`, not of the flat unary pipeline — so the program's natural
   target may be `P_meas_PC` (`EHMeasuredUnaryPC.P_meas_PC_eq_P_meas`, extra hypothesis
   `2^wEmax ≤ cm + rest`) rather than `P_meas`.  Deciding that fork is a PREREQUISITE, not a detail.
4. **ADDER.**  Program: `gRunwayAdd` — one Cuccaro block PER RUNWAY PIECE over
   `⌈(bits + gSep − 1)/gSep⌉` pieces of `2·pieceLen + 1` wires, which is GE2021's title result.
   Audit: ONE `cuccaroAdder` of `span bits = 2·bits + 1` over the whole register.  ⇒ the oblivious
   carry runway is present on the program side and ABSENT on the audit side.
5. **UNLOOKUP.**  Program: `ge2021Unlookup` — the paper's deferred phase correction, two power
   products over the address halves plus masked phase flips (`main.tex:1455-1462`).  Audit:
   `sharedWordRelease` — Gidney's shared √-release, `H ; measure` per word bit.  Different
   circuits; the repo's own `lookupPP` column is where a bridge would have to start.

⇒ HONEST SIZE ESTIMATE: five independent structural obligations, three of which (1, 3, 4) change
the OBJECT rather than the presentation.  Mismatch 3 in particular means the target object may be
the wrong one.  **`ProgramMarginalMatchesMeasuredOracle` is not one lemma away.** -/

/-- ⚠★★★ **THE EIGHT GADGET NAMES §6's MAP USES ALL RESOLVE IN `idealEnv`.**

⚠ STATED EXACTLY: this is `isSome`, i.e. RESOLUTION, not body equality.  It rules out the failure
mode where a name in the map does not exist (in which case `instantiate` would leave a `.call` and
the whole lowering would be `none`), and nothing more.  The BODY-level anchors are the next three
theorems, which pin the rung fold, the two-pass multiplication, and the three-leaf lookup-add. -/
theorem program_modexp_gadget_chain :
    (idealEnv.find "gModExpIdealLoaded").isSome = true
    ∧ (idealEnv.find "gMultiplicationRwLoaded").isSome = true
    ∧ (idealEnv.find "gMultiplyAddRwLoaded").isSome = true
    ∧ (idealEnv.find "gLaRwAtLoaded").isSome = true
    ∧ (idealEnv.find "gLaRunwayAt").isSome = true
    ∧ (idealEnv.find "unaryQROMSegCoh").isSome = true
    ∧ (idealEnv.find "gRunwayAdd").isSome = true
    ∧ (idealEnv.find "ge2021Unlookup").isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **THE PROGRAM'S MODEXP IS A `forRange` OVER `numMults` — the rung schedule, in the
syntax.**  `rfl` against `idealEnv.find "gModExpIdealLoaded"`.  Mismatch (1) of §6: `numMults` is a
single loop bound, with NO two-base split anywhere in the term. -/
theorem program_modexp_is_a_numMults_fold :
    ((idealEnv.find "gModExpIdealLoaded").map (·.body))
      = some (forRange "m" (lit 0) (var "numMults")
          (Circ.call "gMultiplicationRwLoaded"
            [ var "wExp", var "wMul", var "W", var "bits", var "gSep", var "pieceLen", var "pBase"
            , var "wBase", var "addrZone", var "expWire", var "m", var "m", var "numWin"
            , var "numWinMul", var "tSize", var "ctrl", var "cb" ] MapExpr.idM)) := rfl

/-- ⚠★★★★ **ONE PROGRAM RUNG IS TWO SCALED-ADDITION PASSES.**  Body-level `rfl`.  Put beside the
audit's `ehWindowInPlaceReducedAtMulMeasuredUnary = fwd ⨾ accYSwap ⨾ inv`, this is mismatch (2):
the program's rung has NO middle factor at all — the register alternation is carried in the two
passes' `(m + pass) % 2` source/target expressions. -/
theorem program_rung_is_two_passes :
    ∃ a1 a2 : List GExpr,
      ((idealEnv.find "gMultiplicationRwLoaded").map (·.body))
        = some (Circ.call "gMultiplyAddRwLoaded" a1 MapExpr.idM ⨾ Circ.call "gMultiplyAddRwLoaded" a2 MapExpr.idM) :=
  ⟨_, _, rfl⟩

/-- ⚠★★★★★ **THE PROGRAM'S LOOKUP-ADD LEAF IS THREE GADGETS: READ, RUNWAY ADD, UNLOOKUP.**
Body-level `rfl` against `idealEnv.find "gLaRunwayAt"`.  Put beside the audit's
`measuredLookupAddUnary = unary read ⨾ cuccaroAdder ⨾ sharedWordRelease`, this is mismatches (4)
and (5) with both sides in view: `gRunwayAdd` against ONE `cuccaroAdder`, and `ge2021Unlookup`
against `sharedWordRelease`. -/
theorem program_lookupAdd_leaf_is_read_add_unlookup :
    ∃ a1 a2 a3 : List GExpr,
      ((idealEnv.find "gLaRunwayAt").map (·.body))
        = some (Circ.call "unaryQROMSegCoh" a1 MapExpr.idM
            ⨾ Circ.call "gRunwayAdd" a2 MapExpr.idM
            ⨾ Circ.call "ge2021Unlookup" a3 MapExpr.idM) :=
  ⟨_, _, _, rfl⟩

/-- ⚠★★★★★ **THE AUDIT ORACLE IS A `nY + nX`-RUNG TWO-BASE FOLD.**  `rfl` against
`EHMeasuredUnaryOracleChannel`'s D12.  Put beside `program_modexp_is_a_numMults_fold`, this is
mismatch (1) with both sides in view: `numMults` against `nY + nX`, and `mixedScheduleV`/
`mixedInvScheduleV` against nothing at all on the program side. -/
theorem audit_oracle_is_the_rung_fold (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) :
    ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N wY wX nX nY
        g ginv y_inv y_inv_inv
      = foldInPlaceMeasuredUnary dim wEmax wMmax bits N (nY + nX) (concatWidths wY wX nY)
          (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
          (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) := rfl

/-- **THE FACTOR-(2) OBLIGATION, NAMED — and it is the whole of §6's list.**

The program's stage-(4) lowering is `c_equiv` to the shipped measured two-base oracle.

⚠ OPEN, AND LARGE.  Nothing in this module claims it, and no hypothesis-laden approximation to it is
offered: the five mismatches above are independent, and (3) may mean the right target is
`EHMeasuredUnaryPC` rather than `EHMeasuredUnaryPipeline`. -/
def ModexpFactorMatches (dim off wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) : Prop :=
  ∃ x : BaseCom dim,
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStageInst.toBaseCom
          arrs dim idealEnvG off = some x
    ∧ BaseCom.c_equiv x (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax
        bits N wY wX nX nY g ginv y_inv y_inv_inv)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.program_modexp_gadget_chain
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.program_modexp_is_a_numMults_fold
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.program_rung_is_two_passes
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.program_lookupAdd_leaf_is_read_add_unlookup
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification.audit_oracle_is_the_rung_fold

/-! ## §7. ⚠ WHAT IS **NOT** PROVED — the exact residue, as a list rather than as prose.

1. **`ProgramMarginalMatchesMeasuredOracle` itself is OPEN.**  §3 proves only that it SUFFICES and
   that it is WEAKER than the stated channel obligation.  Nothing here claims it.
2. **`ModexpFactorMatches` is OPEN**, and §6 argues it is far from closed — five independent
   structural mismatches, one of which (address layout) may mean the target object is the
   select-swap `EHMeasuredUnaryPC` column rather than the flat unary pipeline.
3. **`QFTFactorMatches` is OPEN**, and `qft_factor_widths_disagree_at_the_repo_witness` shows it is
   not even well-posed at the repo's own witness parameters.
4. **The coset-prep and wire-route sub-factors of `init` are untouched.**  §4 closes ONE of the
   three sub-factors of `ehTwoBaseAtMulInitGateWithScratch`, and even that one carries a live wire-map
   hypothesis (`off + 400 = eBaseDefaultVMul wEmax wMmax bits`) which is NOT discharged anywhere: no
   theorem in this repo maps `idealEnvG`'s absolute wire numbers onto the Audit column's layout.
   That wire map is a PREREQUISITE for every factor, not just this one.
5. **§2 is not a refutation.**  `channel_match_forces_a_pure_readout` states what the channel
   obligation demands; it does not prove the demand unsatisfiable.  Proving THAT needs the
   dephasing computation on `FormalRV.Framework.proj` (`Core/UnitaryOps.lean:912`) — that
   `P₀ ρ P₀ + P₁ ρ P₁` annihilates every coherence across the measured wire — which is not
   attempted here.
6. **No resource or cost claim** of any kind is made about either object in this module. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification
