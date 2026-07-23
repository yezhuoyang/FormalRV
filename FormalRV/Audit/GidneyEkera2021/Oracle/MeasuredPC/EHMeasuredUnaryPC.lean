/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC
  ═══════════════════════════════════════════════════════════════════════════════
  ★ INTEGRATE the PAPER-CONSISTENT (ZERO extra ancillae) select-swap √-cost gadget
  `measuredLookupAddUnarySplitPC` into the R4 measured-unary EH oracle / pipeline, so
  that ONE object (i) FACTORS an n-bit RSA modulus end-to-end (inheriting Gap A) AND
  (ii) has the PAPER √-cost via the CANONICAL `Resource/` `comRVecP` counter with the
  `componentwiseUpper` (one-runtime-path) branch policy.

  ── THE REUSE CHAIN (instantiated, NOT re-proved) ───────────────────────────────
  * D4 `measuredLookupAddUnarySplitPC_channel_eq_flat` (MeasuredLookupAddUnarySplitPC):
      `c_eval (PC gadget) = c_eval (flat measuredLookupAddUnary)` on the clean family.
      THE KEY HANDLE — the PC gadget's density channel is byte-identical to the flat
      one, so the PC gadget also = conj by the Bennett twin
      (`measuredLookupAddUnary_channel_twinConj`) — for FREE, modulo `2^w1 ≤ bits`.
  * The FLAT R4 fold chain (`EHMeasuredUnaryOracleChannel`): step → pass → reduced
      pass → in-place → rung-fold → two-base oracle (D12/D13), every layer a
      conjugation by the SAME reversible twin `…BennettRev`, threading
      `WorkspaceCleanW`.  We MIRROR this fold with the PC step, proving EACH LAYER =
      conj by the SAME twin, so `c_eval (PC oracle) = conj by twin = c_eval (flat D12)`.
  * `EHMeasuredUnaryPipeline` / `EHMeasuredUnaryMultiRun`: the pipeline channel =
      `pureDensity (colReindex phiTwin)` and Gap A (the measured object FACTORS N).
      Because the PC oracle = conj by the SAME twin, its pipeline channel is the SAME
      `phiTwin`, so the WHOLE Gap A factoring transports onto the PC (paper-consistent,
      zero-ancilla) object VERBATIM.
  * Canonical count: `FormalRV.Resource.comRVecP .componentwiseUpper` — the ONE
      runtime-path counter.  On the PC gadget's UNIFORM measurement tree the
      componentwise-`max` of the two (equal) branches is ONE leaf, so the per-lookup
      `.t` is `7·((2^(wE+wM)−1)[read] + 2·bits[add] + (4(2^w1−1)+2(2^w2−1))[SPLIT
      √-fixup])` — the PAPER √-structure (5305/lookup at RSA-2048), NOT the `2^bits`
      static-tree blow-up of the default `.staticProgram` policy.

  ── DELIVERABLES ────────────────────────────────────────────────────────────────
  PART 1  the FOLD-CONGRUENCE `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC_channel_eq_flat`
          (PC two-base oracle channel = flat D12 oracle channel on `WorkspaceCleanW`),
          then the PC pipeline + its Gap A factoring transport.
  PART 2  the CANONICAL `comRVecP .componentwiseUpper` `.t` = paper √-count on the
          LITERAL PC density oracle.
  PART 3  ONE unified theorem: (i) PART 1 factoring + (ii) PART 2 paper √-count, on the
          SAME PC object, at the SAME schedule params.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
  Supersession: the bespoke EGate skeleton count of `EHMeasuredUnaryCount.lean`
  (`EGate.toffoli`) is SUPERSEDED by the CANONICAL `comRVecP` count in PART 2 here.
-/
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddUnarySplitPC
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryOracleChannel
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryPipeline
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryMultiRun
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Resource.BaseComTCount
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryResourceVector
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredBabbushLookupAddShared
open FormalRV.Framework (funbool_to_nat funbool_to_nat_testBit funbool_to_nat_lt)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasuredCoherentCircuit (conj_eq_pushed_superposition)
open FormalRV.Shor.MeasuredBabbushReadChannel (babbushReadInPlaceRev babbushReadInPlaceRev_wellTyped)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd
  (measuredLookupAddUnary CleanUnaryLookupInput)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC
  (measuredLookupAddUnarySplitPC measuredLookupAddUnarySplitPC_channel_eq_flat)
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel (WorkspaceCleanW)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary
  (expWindowStepOfAtMulMeasuredUnary concatAddr)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnaryTwinConj
  (measuredLookupAddUnary_channel_twinConj)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (stepBennettRev passBennettRev passBennettRev_wellTyped stepBennettRev_cuccaro_wellTyped
   passBennettRev_preserves_workspace
   ehWindowInPlaceReducedAtMul_BennettRev ehWindowInPlaceReducedAtMul_BennettRev_wellTyped
   foldInPlaceBennettRev foldInPlaceBennettRev_wellTyped
   ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel
  (passBennettRev_preserves_workspaceW accYSwap_preserves_workspaceW
   ehWindowInPlaceReducedAtMul_BennettRev_preserves_workspaceW
   foldInPlaceBennettRev_preserves_workspaceW)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV mixedInvScheduleV widthsOf_pos_le)
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin expTableModNMul)
open FormalRV.Framework (uc_eval kron_vec)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul eBaseDefaultVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline
  (ehInitBasis ehInitIndex ehInitAmp kron_foldIdealStateAtMul_basis0_flat)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
  (ehInitBasis_workspaceCleanW measuredUnaryPipeline measuredUnaryPipeline_channel)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW_widthsOf widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (U_post fullDim_eq_Bdim phiTwin wSched gSched cSched)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Framework (uc_eval_seq)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW_succ prefixW_mono prefixW_concat_high)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity partialMeasDensity_outer)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity (prob_partial_meas_colReindex)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone (pairIdx)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun
  (P_meas P_meas_eq_P_phys ehMul_measuredUnary_from_zero_factors_end_to_end_FULL)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Resource
open FormalRV.Framework (tGateCount)
open FormalRV.Shor.MeasuredBabbushReadChannel (babbushReadInPlaceCoh)
open FormalRV.Shor.SplitPhaseFixupPos
  (phaseupPos splitPhaseLookupPos oneHotReadPos czPhaseLoLookupPos czPhaseWalkPos czRowPos)
open FormalRV.Shor.WindowedCircuit (grayWalk wordCnotsAt)
open FormalRV.BQAlgo (cx_gates_from_indices tcount_cx_gates_zero)
open FormalRV.Shor.PhaseLookupFixup (enterSeg)
open Matrix

noncomputable section

/-! ## §1. PART 1 — the PC measured lookup-add gadget's TWIN-CONJUGATION channel.

The KEY handle D4 (`measuredLookupAddUnarySplitPC_channel_eq_flat`) says the PC gadget's
density channel EQUALS the flat `measuredLookupAddUnary`'s on the clean family; the flat
one = conj by the Bennett twin `babbushLookupAddBennettRev` (R4.2's
`measuredLookupAddUnary_channel_twinConj`).  So the PC gadget = conj by the SAME twin.
The ONLY extra hypothesis over R4.2 is `2^w1 ≤ bits` (paper `√(2^g) ≤ n`). -/

/-- **★ D4′ — the PC gadget's twin-conjugation channel.**  On a per-branch
    `CleanUnaryLookupInput`, the PAPER-CONSISTENT select-swap measured lookup-add
    `measuredLookupAddUnarySplitPC` has the SAME twin-conjugation channel (conj by
    `babbushLookupAddBennettRev`) as the flat `measuredLookupAddUnary` — via D4 (channel
    equality) chained through R4.2's `measuredLookupAddUnary_channel_twinConj`.  Extra
    hypothesis `2^w1 ≤ bits` (ZERO extra ancillae). -/
theorem measuredLookupAddUnarySplitPC_channel_twinConj
    {dim : Nat} {ι : Type*} (w1 w2 bits q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hw1 : 2 ^ w1 ≤ bits)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hclean : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (e i)) :
    c_eval (measuredLookupAddUnarySplitPC w1 w2 bits q_start T dim)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev (w1 + w2) bits q_start T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (babbushLookupAddBennettRev (w1 + w2) bits q_start T)))ᴴ := by
  rw [measuredLookupAddUnarySplitPC_channel_eq_flat w1 w2 bits q_start T s α e a hw hq hw1 hdim hclean,
      measuredLookupAddUnary_channel_twinConj w1 w2 bits q_start T s α e a hw hq hdim hclean]

/-! ## §2. PART 1 — the PC window STEP (byte-mirror of the flat step, PC gadget in middle). -/

/-- **★ The PAPER-CONSISTENT select-swap measured EH mul-window STEP** (a `BaseCom`):
    the SAME 5-gate shape (copyMul ; copyExp ; [middle] ; copyExp ; copyMul) as the flat
    `expWindowStepOfAtMulMeasuredUnary`, with the middle swapped from the flat
    `measuredLookupAddUnary` to the PAPER-CONSISTENT select-swap gadget
    `measuredLookupAddUnarySplitPC` (ZERO extra ancillae). -/
def expWindowStepOfAtMulMeasuredUnarySplitPC (dim wEmax wMmax wk wMj bits q_start w1 w2
    yBase eBase eOff jOff : Nat) (T : Nat → Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq (Com.useq
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (measuredLookupAddUnarySplitPC w1 w2 bits q_start T dim))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))

/-- **★ D3′ — the PC window-step channel = conj by the SAME twin `stepBennettRev`.**
    Byte-mirror of `expWindowStepOfAtMulMeasuredUnary_channel_workspaceCleanW`, with the
    middle firing `measuredLookupAddUnarySplitPC_channel_twinConj` (D4′) in place of the
    flat `measuredLookupAddUnary_channel_twinConj`.  Both conclude conj by
    `babbushLookupAddBennettRev`, so the copy-push scaffolding is IDENTICAL.  The one
    extra hypothesis over the flat step is `2^w1 ≤ bits` (paper `√(2^g) ≤ n`). -/
theorem expWindowStepOfAtMulMeasuredUnarySplitPC_channel_workspaceCleanW
    {dim : Nat} {ι : Type*}
    (wEmax wMmax wk wMj bits q_start w1 w2 yBase eBase eOff jOff : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hn : 0 < w1 + w2) (hEMeq : wEmax + wMmax = w1 + w2)
    (hq : 2 * (w1 + w2) < q_start) (hw1 : 2 ^ w1 ≤ bits) (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hwsum : wMj + wk ≤ wEmax + wMmax)
    (hwt_copyMul : Gate.WellTyped dim (copyWindowAt wMj (yBase + jOff) 0 0))
    (hwt_copyExp : Gate.WellTyped dim (copyWindowAt wk (eBase + eOff) 0 wMj))
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits q_start (e i)) :
    c_eval (expWindowStepOfAtMulMeasuredUnarySplitPC dim wEmax wMmax wk wMj bits q_start w1 w2
        yBase eBase eOff jOff T)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T)))ᴴ := by
  have hWn : 0 < wEmax + wMmax := by rw [hEMeq]; exact hn
  have hWq : 2 * (wEmax + wMmax) < q_start := by rw [hEMeq]; exact hq
  -- ════ well-typedness of the Bennett reversible lookup-add + the twin step ════
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j _ => by unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * (wEmax + wMmax) < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hwt_lookupRev : Gate.WellTyped dim (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T) := by
    have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev (wEmax + wMmax) (addendIdx q_start) bits T) :=
      babbushReadInPlaceRev_wellTyped (wEmax + wMmax) bits (addendIdx q_start) T dim hWn (by omega)
        (fun j hj => ⟨hpos_lt j hj, hpos_high j hj⟩)
    exact ⟨⟨hwt_readRev, cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)⟩, hwt_readRev⟩
  have hwt_step : Gate.WellTyped dim (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T) :=
    ⟨⟨⟨⟨hwt_copyMul, hwt_copyExp⟩, hwt_lookupRev⟩, hwt_copyExp⟩, hwt_copyMul⟩
  -- ════ the two post-copy families ════
  set cw1 : ι → Nat → Bool := fun i => Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) (e i)
    with hcw1
  set cw : ι → Nat → Bool := fun i => Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj) (cw1 i)
    with hcw
  set v : ι → Nat := fun i => funbool_to_nat (wEmax + wMmax)
    (fun m => cw i (ulookup_address_idx (wEmax + wMmax - 1 - m))) with hv
  have hcw_ctrl : ∀ i ∈ s, cw i ulookup_ctrl_idx = true := fun i hi => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) ulookup_ctrl_idx
          (fun m _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact (hwc i hi).1.1
  have hcw_and : ∀ i ∈ s, ∀ k, k < wEmax + wMmax → cw i (ulookup_and_idx k) = false := fun i hi k hk => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) (ulookup_and_idx k)
          (fun m _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact (hwc i hi).1.2 k hk
  have hcw_word : ∀ i ∈ s, ∀ j, j < bits → cw i (addendIdx q_start j) = false := fun i hi j hj => by
    simp only [hcw, hcw1]
    rw [copyWindowAt_frame wk (eBase + eOff) 0 wMj _ (addendIdx q_start j)
          (fun m _ => by unfold ulookup_address_idx addendIdx; omega),
        copyWindowAt_frame wMj (yBase + jOff) 0 0 (e i) (addendIdx q_start j)
          (fun m _ => by unfold ulookup_address_idx addendIdx; omega)]
    exact (hwc i hi).2 j hj
  have hcw_addr : ∀ i ∈ s, ∀ k, k < wEmax + wMmax → cw i (ulookup_address_idx k) = (v i).testBit k :=
    fun i hi k hk => by
      simp only [hv]
      rw [funbool_to_nat_testBit (wEmax + wMmax) _ k hk]
      congr 2
      omega
  have hclean_mid : ∀ i ∈ s, CleanUnaryLookupInput (wEmax + wMmax) bits q_start T (v i) (cw i) := fun i hi =>
    { hctrl := hcw_ctrl i hi, haddr := hcw_addr i hi, hand := hcw_and i hi
      hword := hcw_word i hi, ha := funbool_to_nat_lt _ _ }
  have hclean_mid' : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (v i) (cw i) := by
    rw [← hEMeq]; exact hclean_mid
  -- ════ per-block fold equalities ════
  have f1 : ∀ i, Gate.applyNat (copyWindowAt wMj (yBase + jOff) 0 0) (e i) = cw1 i := fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj) (cw1 i) = cw i := fun _ => rfl
  -- ════ THE FOLD ════
  unfold expWindowStepOfAtMulMeasuredUnarySplitPC
  simp only [c_eval_useq]
  rw [embedU_gate_on_superposition (copyWindowAt wMj (yBase + jOff) 0 0) hwt_copyMul s α e]
  simp only [f1]
  rw [embedU_gate_on_superposition (copyWindowAt wk (eBase + eOff) 0 wMj) hwt_copyExp s α cw1]
  simp only [f2]
  -- ★ the PC √-release gadget — D4′ (conj by the SAME twin), at read width `w1 + w2`.
  rw [measuredLookupAddUnarySplitPC_channel_twinConj w1 w2 bits q_start T s α cw v hn hq hw1 hdim hclean_mid']
  rw [← hEMeq]
  rw [conj_eq_pushed_superposition (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T)
        hwt_lookupRev s α cw]
  rw [embedU_gate_on_superposition (copyWindowAt wk (eBase + eOff) 0 wMj) hwt_copyExp s α
        (fun i => Gate.applyNat (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T) (cw i))]
  rw [embedU_gate_on_superposition (copyWindowAt wMj (yBase + jOff) 0 0) hwt_copyMul s α
        (fun i => Gate.applyNat (copyWindowAt wk (eBase + eOff) 0 wMj)
          (Gate.applyNat (babbushLookupAddBennettRev (wEmax + wMmax) bits q_start T) (cw i)))]
  rw [conj_eq_pushed_superposition (stepBennettRev wEmax wMmax wk wMj bits q_start yBase eBase eOff jOff T)
        hwt_step s α e]
  refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
  congr 1

/-! ## §3. PART 1 — the PC window PASS + its channel (byte-mirror of D4/D5). -/

/-- **★ D4′ — the PC measured-unary window pass** (a `BaseCom`): byte-mirror of
    `passMeasuredUnary`, with the PC step swapped in. -/
def passMeasuredUnarySplitPC (dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff numWin : Nat)
    (Tfam : Nat → Nat → Nat) : BaseCom dim :=
  (List.range numWin).foldl
    (fun G j => Com.useq G (expWindowStepOfAtMulMeasuredUnarySplitPC dim wEmax wMmax wk
      (mulWidths bits wMmax j) bits q_start w1 w2 yBase eBase eOff
      (prefixW (mulWidths bits wMmax) j) (Tfam j)))
    (Com.embedU (Gate.toUCom dim Gate.I))

/-- **★ D5′ — the PC window-pass channel = conj by the SAME twin `passBennettRev`.**
    Byte-mirror of `passMeasuredUnary_channel` with the PC step channel D3′; the extra
    hypothesis is `2^w1 ≤ bits`. -/
theorem passMeasuredUnarySplitPC_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff numWin : Nat) (Tfam : Nat → Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hn : 0 < w1 + w2) (hEMeq : wEmax + wMmax = w1 + w2)
    (hq : 2 * (w1 + w2) < q_start) (hw1 : 2 ^ w1 ≤ bits) (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hwt_step : ∀ j, j < numWin → Gate.WellTyped dim (stepBennettRev wEmax wMmax wk
      (mulWidths bits wMmax j) bits q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j)
      (Tfam j)))
    (hwt_copyMul : ∀ j, j < numWin → Gate.WellTyped dim
      (copyWindowAt (mulWidths bits wMmax j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0))
    (hwt_copyExp : ∀ j, j < numWin → Gate.WellTyped dim
      (copyWindowAt wk (eBase + eOff) 0 (mulWidths bits wMmax j)))
    (hwsum : ∀ j, j < numWin → mulWidths bits wMmax j + wk ≤ wEmax + wMmax)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits q_start (e i)) :
    ∀ n, n ≤ numWin →
      c_eval (passMeasuredUnarySplitPC dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff n Tfam)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        = uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam))
            * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
            * (uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)))ᴴ := by
  have hWn : 0 < wEmax + wMmax := by rw [hEMeq]; exact hn
  have hWq : 2 * (wEmax + wMmax) < q_start := by rw [hEMeq]; exact hq
  intro n
  induction n with
  | zero =>
    intro _
    simp only [passMeasuredUnarySplitPC, passBennettRev, List.range_zero, List.foldl_nil, c_eval_embedU]
  | succ n ih =>
    intro hn'
    have hn'' : n ≤ numWin := by omega
    have hsplit_m : passMeasuredUnarySplitPC dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff (n + 1) Tfam
        = Com.useq (passMeasuredUnarySplitPC dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff n Tfam)
            (expWindowStepOfAtMulMeasuredUnarySplitPC dim wEmax wMmax wk (mulWidths bits wMmax n) bits q_start
              w1 w2 yBase eBase eOff (prefixW (mulWidths bits wMmax) n) (Tfam n)) := by
      unfold passMeasuredUnarySplitPC
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff (n + 1) Tfam
        = Gate.seq (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
            (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
              (prefixW (mulWidths bits wMmax) n) (Tfam n)) := by
      unfold passBennettRev
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, c_eval_useq, ih hn'']
    have hwt_fold : Gate.WellTyped dim
        (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) :=
      passBennettRev_wellTyped dim wEmax wMmax wk bits q_start yBase eBase eOff numWin Tfam
        (by omega) hwt_step n hn''
    rw [conj_eq_pushed_superposition (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
          hwt_fold s α e]
    set gn : ι → Nat → Bool :=
      fun i => Gate.applyNat (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam) (e i)
      with hgn
    have hgn_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits q_start (gn i) := fun i hi =>
      passBennettRev_preserves_workspaceW wEmax wMmax wk bits q_start yBase eBase eOff numWin Tfam
        hWn hWq hwsum n hn'' (e i) (hwc i hi)
    rw [expWindowStepOfAtMulMeasuredUnarySplitPC_channel_workspaceCleanW wEmax wMmax wk
          (mulWidths bits wMmax n) bits q_start w1 w2 yBase eBase eOff (prefixW (mulWidths bits wMmax) n)
          (Tfam n) s α gn hn hEMeq hq hw1 hdim (hwsum n (by omega)) (hwt_copyMul n (by omega))
          (hwt_copyExp n (by omega)) hgn_wc,
        hsplit_u,
        conj_eq_pushed_superposition (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits
          q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) n) (Tfam n)) (hwt_step n (by omega)) s α gn,
        conj_eq_pushed_superposition (Gate.seq
          (passBennettRev wEmax wMmax wk bits q_start yBase eBase eOff n Tfam)
          (stepBennettRev wEmax wMmax wk (mulWidths bits wMmax n) bits q_start yBase eBase eOff
            (prefixW (mulWidths bits wMmax) n) (Tfam n))) ⟨hwt_fold, hwt_step n (by omega)⟩ s α e]
    refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
    congr 1

/-- **★ D6′ — the PC reduced-pass channel** (concrete cuccaro layout, generic Tfam) —
    conj by the SAME twin `passBennettRev`.  Byte-mirror of `reducedPassMeasuredUnary_channel`
    (D6), instantiating D5′; `w1/w2 = wEmax/wMmax` (so `hEMeq = rfl`).  The extra
    hypothesis `2^wEmax ≤ bits` (paper `√(2^g) ≤ n`, since `w1 = wEmax`). -/
theorem reducedPassMeasuredUnarySplitPC_channel
    {dim : Nat} {ι : Type*} (wEmax wMmax bits Le : Nat) (w : Nat → Nat) (k : Nat)
    (Tfam : Nat → Nat → Nat) (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax) (hw1 : 2 ^ wEmax ≤ bits)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    c_eval (passMeasuredUnarySplitPC dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
        (mulNumWin bits wMmax) Tfam)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
            (mulNumWin bits wMmax) Tfam))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
              (mulNumWin bits wMmax) Tfam)))ᴴ := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hwt_step : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim (stepBennettRev wEmax wMmax
      (w k) (mulWidths bits wMmax j) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j) (Tfam j)) :=
    fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w (Tfam j) k j dim
      hwEM hb1 hwk hkfit hwMmax hj hdim
  have hwt_copyMul : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim
      (copyWindowAt (mulWidths bits wMmax j)
        ((1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits) + prefixW (mulWidths bits wMmax) j) 0 0) :=
    fun j hj => (hwt_step j hj).1.1.1.1
  have hwt_copyExp : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim
      (copyWindowAt (w k) ((1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) + prefixW w k) 0
        (mulWidths bits wMmax j)) :=
    fun j hj => (hwt_step j hj).1.1.1.2
  have hwsum : ∀ j, j < mulNumWin bits wMmax → mulWidths bits wMmax j + w k ≤ wEmax + wMmax :=
    fun j hj => by
      have := (widthsOf_pos_le bits wMmax hwMmax j hj).2
      simp only [mulWidths] at this ⊢; omega
  exact passMeasuredUnarySplitPC_channel wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
    Tfam s α e hwEM rfl (by omega) hw1 (by omega) hwt_step hwt_copyMul hwt_copyExp hwsum hwc
    (mulNumWin bits wMmax) (le_refl _)

/-! ## §4. PART 1 — the PC in-place window + rung-fold + TWO-BASE oracle channels. -/

/-- **★ D8′ — the PC in-place window** (a `BaseCom`): byte-mirror of
    `ehWindowInPlaceReducedAtMulMeasuredUnary`, PC pass swapped in. -/
def ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC (dim wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) : BaseCom dim :=
  Com.useq (Com.useq
    (passMeasuredUnarySplitPC dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
    (Com.embedU (Gate.toUCom dim (accYSwap cuccaroAdder (wEmax + wMmax) bits))))
    (passMeasuredUnarySplitPC dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))

/-- **★ D9′ — the PC in-place window channel = conj by the SAME twin
    `ehWindowInPlaceReducedAtMul_BennettRev`.**  Byte-mirror of
    `ehWindowInPlaceReducedAtMulMeasuredUnary_channel`, PC reduced-pass (D6′) swapped in.
    Extra hypothesis `2^wEmax ≤ bits`. -/
theorem ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax) (hw1 : 2 ^ wEmax ≤ bits)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    c_eval (ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC dim wEmax wMmax bits g_k g_kinv N w k)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k)))ᴴ := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hwt_step_fwd : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim (stepBennettRev wEmax wMmax
      (w k) ((mulWidths bits wMmax) j) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j)
      (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w
      (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
      k j dim hwEM hb1 hwk hkfit hwMmax hj hdim
  have hwt_step_inv : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim (stepBennettRev wEmax wMmax
      (w k) ((mulWidths bits wMmax) j) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (prefixW (mulWidths bits wMmax) j)
      (expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    fun j hj => stepBennettRev_cuccaro_wellTyped wEmax wMmax bits Le w
      (expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
      k j dim hwEM hb1 hwk hkfit hwMmax hj hdim
  have hwt_fwd : Gate.WellTyped dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    passBennettRev_wellTyped dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      _ (by omega) hwt_step_fwd (mulNumWin bits wMmax) (le_refl _)
  have hwt_swap : Gate.WellTyped dim (accYSwap cuccaroAdder (wEmax + wMmax) bits) :=
    accYSwap_cuccaro_wellTyped (wEmax + wMmax) bits dim (by omega)
  have hwt_inv : Gate.WellTyped dim (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) :=
    passBennettRev_wellTyped dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      _ (by omega) hwt_step_inv (mulNumWin bits wMmax) (le_refl _)
  have hwt_step : Gate.WellTyped dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k) :=
    ⟨⟨hwt_fwd, hwt_swap⟩, hwt_inv⟩
  set g1 : ι → Nat → Bool := fun i => Gate.applyNat (passBennettRev wEmax wMmax (w k) bits
    (1 + 2 * (wEmax + wMmax)) (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
    (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) (e i)
    with hg1
  set g2 : ι → Nat → Bool := fun i => Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) (g1 i)
    with hg2
  have hg1_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (g1 i) := fun i hi =>
    passBennettRev_preserves_workspaceW wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax) _
      (by omega) (by omega)
      (fun j hj => by
        have := (widthsOf_pos_le bits wMmax hwMmax j hj).2
        simp only [mulWidths] at this ⊢; omega)
      (mulNumWin bits wMmax) (le_refl _) (e i) (hwc i hi)
  have hg2_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (g2 i) := fun i hi =>
    accYSwap_preserves_workspaceW wEmax wMmax bits (g1 i) (hg1_wc i hi)
  have f1 : ∀ i, Gate.applyNat (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))) (e i)
      = g1 i := fun _ => rfl
  have f2 : ∀ i, Gate.applyNat (accYSwap cuccaroAdder (wEmax + wMmax) bits) (g1 i) = g2 i := fun _ => rfl
  unfold ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC
  simp only [c_eval_useq]
  rw [reducedPassMeasuredUnarySplitPC_channel wEmax wMmax bits Le w k
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        s α e hwEM hb1 hwk hkfit hwMmax hw1 hdim hwc,
      conj_eq_pushed_superposition (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
        hwt_fwd s α e]
  simp only [f1]
  rw [embedU_gate_on_superposition (accYSwap cuccaroAdder (wEmax + wMmax) bits) hwt_swap s α g1]
  simp only [f2]
  rw [reducedPassMeasuredUnarySplitPC_channel wEmax wMmax bits Le w k
        (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        s α g2 hwEM hb1 hwk hkfit hwMmax hw1 hdim hg2_wc,
      conj_eq_pushed_superposition (passBennettRev wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
        (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
        hwt_inv s α g2]
  rw [conj_eq_pushed_superposition (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k)
        hwt_step s α e]
  refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
  congr 1

/-- **★ D10′ — the PC rung-fold** (a `BaseCom`): byte-mirror of `foldInPlaceMeasuredUnary`. -/
def foldInPlaceMeasuredUnarySplitPC (dim wEmax wMmax bits N t : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) :
    BaseCom dim :=
  (List.range t).foldl
    (fun G k => Com.useq G (ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC dim wEmax wMmax bits
      (gSchedule k) (ginvSchedule k) N w k))
    (Com.embedU (Gate.toUCom dim Gate.I))

/-- **★ D11′ — the PC rung-fold channel = conj by the SAME twin `foldInPlaceBennettRev`.**
    Byte-mirror of `foldInPlaceMeasuredUnary_channel`, PC in-place window (D9′) swapped in. -/
theorem foldInPlaceMeasuredUnarySplitPC_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le N : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (T : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax) (hw1 : 2 ^ wEmax ≤ bits)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < T → w k ≤ wEmax) (hkfit : ∀ k, k < T → prefixW w k + w k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    ∀ n, n ≤ T →
      c_eval (foldInPlaceMeasuredUnarySplitPC dim wEmax wMmax bits N n w gSchedule ginvSchedule)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        = uc_eval (Gate.toUCom dim (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule))
            * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
            * (uc_eval (Gate.toUCom dim (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule)))ᴴ := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [foldInPlaceMeasuredUnarySplitPC, foldInPlaceBennettRev, List.range_zero, List.foldl_nil,
      c_eval_embedU]
  | succ n ih =>
    intro hn
    have hn' : n ≤ T := by omega
    have hsplit_m : foldInPlaceMeasuredUnarySplitPC dim wEmax wMmax bits N (n + 1) w gSchedule ginvSchedule
        = Com.useq (foldInPlaceMeasuredUnarySplitPC dim wEmax wMmax bits N n w gSchedule ginvSchedule)
            (ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC dim wEmax wMmax bits
              (gSchedule n) (ginvSchedule n) N w n) := by
      unfold foldInPlaceMeasuredUnarySplitPC
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit_u : foldInPlaceBennettRev wEmax wMmax bits N (n + 1) w gSchedule ginvSchedule
        = Gate.seq (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule)
            (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
              (gSchedule n) (ginvSchedule n) N w n) := by
      unfold foldInPlaceBennettRev
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit_m, c_eval_useq, ih hn']
    have hwt_fold : Gate.WellTyped dim
        (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule) :=
      foldInPlaceBennettRev_wellTyped dim wEmax wMmax bits Le N w gSchedule ginvSchedule n
        hwEM hb1 hwMmax hdim (fun k hk => hwk k (by omega)) (fun k hk => hkfit k (by omega))
    rw [conj_eq_pushed_superposition
          (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule) hwt_fold s α e]
    set gn : ι → Nat → Bool :=
      fun i => Gate.applyNat (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule) (e i)
      with hgn
    have hgn_wc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (gn i) := fun i hi =>
      foldInPlaceBennettRev_preserves_workspaceW wEmax wMmax bits N T w gSchedule ginvSchedule
        hwEM hwMmax hwk n hn' (e i) (hwc i hi)
    have hwt_rung : Gate.WellTyped dim (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
        (gSchedule n) (ginvSchedule n) N w n) :=
      ehWindowInPlaceReducedAtMul_BennettRev_wellTyped wEmax wMmax bits Le
        (gSchedule n) (ginvSchedule n) N w n dim hwEM hb1 (hwk n (by omega)) (hkfit n (by omega))
        hwMmax hdim
    rw [ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC_channel wEmax wMmax bits Le
          (gSchedule n) (ginvSchedule n) N w n s α gn hwEM hb1 (hwk n (by omega)) (hkfit n (by omega))
          hwMmax hw1 hdim hgn_wc,
        hsplit_u,
        conj_eq_pushed_superposition (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
          (gSchedule n) (ginvSchedule n) N w n) hwt_rung s α gn,
        conj_eq_pushed_superposition (Gate.seq
          (foldInPlaceBennettRev wEmax wMmax bits N n w gSchedule ginvSchedule)
          (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits
            (gSchedule n) (ginvSchedule n) N w n)) ⟨hwt_fold, hwt_rung⟩ s α e]
    refine congrArg (fun M => M * Mᴴ) (Finset.sum_congr rfl (fun i _ => ?_))
    congr 1

/-- **★ D12′ — the PAPER-CONSISTENT select-swap two-base EH oracle** (a `BaseCom`):
    byte-mirror of `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary` (D12) with the
    PC rung-fold swapped in.  ZERO extra ancillae — the paper's construction. -/
def ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC (dim wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) : BaseCom dim :=
  foldInPlaceMeasuredUnarySplitPC dim wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-- **★ D13′ — THE PC two-base EH oracle channel = conj by the SAME twin
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev`.**  Byte-mirror of D13
    (`ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary_channel`), a direct
    instantiation of D11′.  Same twin, same args — the SAME twin the flat D13 uses. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC_channel
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax) (hw1 : 2 ^ wEmax ≤ bits)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    c_eval (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N
            wY wX nX nY g ginv y_inv y_inv_inv))
          * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
          * (uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax
              bits N wY wX nX nY g ginv y_inv y_inv_inv)))ᴴ := by
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
    ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
  exact foldInPlaceMeasuredUnarySplitPC_channel wEmax wMmax bits Le N (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) (nY + nX)
    s α e hwEM hb1 hwMmax hw1 hdim hwk hkfit hwc (nY + nX) (le_refl _)

/-! ## §5. PART 1 — THE FOLD-CONGRUENCE: PC oracle channel = flat D12 oracle channel. -/

/-- **★★★ PART 1 FOLD-CONGRUENCE.**  On a `WorkspaceCleanW` superposition, the
    PAPER-CONSISTENT select-swap two-base EH oracle (D12′) has the SAME density channel
    as the flat measured-unary two-base oracle (D12,
    `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary`): BOTH equal conjugation by
    the SAME reversible Bennett twin `…BennettRev`.  Proven by chaining the PC oracle
    channel (D13′) with the flat oracle channel (D13) — both conj by the SAME twin.  The
    ONE extra hypothesis over the flat fold is `2^wEmax ≤ bits` (paper `√(2^g) ≤ n`). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC_channel_eq_flat
    {dim : Nat} {ι : Type*}
    (wEmax wMmax bits Le N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax) (hw1 : 2 ^ wEmax ≤ bits)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX → prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax)) (e i)) :
    c_eval (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = c_eval (FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
          dim wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ) := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC_channel wEmax wMmax bits Le N
        wY wX nX nY g ginv y_inv y_inv_inv s α e hwEM hb1 hwMmax hw1 hdim hwk hkfit hwc,
      FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary_channel
        wEmax wMmax bits Le N wY wX nX nY g ginv y_inv y_inv_inv s α e hwEM hb1 hwMmax hdim hwk hkfit hwc]

/-! ## §6. PART 1 — the PC PIPELINE and its factoring transport. -/

/-- **★ D2′ — the PC oracle-stage density push** (mirror of `measuredUnaryOracle_stage_push`,
    D13′ swapped for D13).  The PC two-base oracle's channel on
    `pureDensity (kron(foldIdealStateAtMul…0, basis0))` at `fullDim` equals `pureDensity` of
    the reversible twin oracle acting on the same vector — the SAME RHS as the flat push. -/
theorem measuredUnarySplitPCOracle_stage_push
    (wEmax wMmax bits Le N cm scratch : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax) (hw1 : 2 ^ wEmax ≤ bits)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le
        ≤ expTopIdxVMul wEmax wMmax bits Le + scratch)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX →
        prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le) :
    c_eval
        (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
          (expTopIdxVMul wEmax wMmax bits Le + scratch) wEmax wMmax bits N wY wX nX nY
          g ginv y_inv y_inv_inv)
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch)))
      = FormalRV.Shor.MeasuredQPE.pureDensity
          (FormalRV.Framework.uc_eval
              (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le + scratch)
                (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                  wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
            * kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0)
                (basis0 scratch)) := by
  rw [kron_foldIdealStateAtMul_basis0_flat wEmax wMmax bits Le N cm scratch w gSchedule c]
  unfold FormalRV.Shor.MeasuredQPE.pureDensity
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC_channel
        wEmax wMmax bits Le N wY wX nX nY g ginv y_inv y_inv_inv
        (ehInitIndex (bits := bits) Le N cm w gSchedule)
        (ehInitAmp bits cm c) (ehInitBasis wEmax wMmax bits Le scratch)
        hwEM hb1 hwMmax hw1 hdim hwk hkfit
        (fun i _ => ehInitBasis_workspaceCleanW wEmax wMmax bits Le scratch i),
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product]

/-- **★ D3′ — the PC EH pipeline circuit `C`** : `init ; PC two-base oracle ; U_post`.
    BYTE-mirror of `measuredUnaryPipeline` with the oracle stage swapped to the
    PAPER-CONSISTENT select-swap oracle (D12′).  Same init gate, same `U_post`, same
    `fullDim`. -/
def measuredUnaryPipelineSplitPC (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    FormalRV.Framework.BaseCom
      (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        + 2 * (cm + rest)) :=
  Com.useq (Com.useq
    (Com.embedU (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
        (1 + 2 * (wEmax + wMmax) + (cm + rest))
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
        (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
        (by
          have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
          have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
          have hb := params.hbudget
          have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
          omega)
        (by unfold totalTC eBaseDefaultVMul; omega)))
    (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
      (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest))
      wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
    (Com.embedU (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))))

/-- **★ D4′ — the PC pipeline channel reduction** (VERBATIM copy of
    `measuredUnary_pipeline_channel_reduction`, oracle → D12′, internal push → D2′).
    Same `h_init` / `h_post` hypotheses (`h_post` references the SAME twin, unchanged). -/
theorem measuredUnarySplitPC_pipeline_channel_reduction
    (wEmax wMmax bits Le N cm scratch : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (initGate U_post :
      FormalRV.Framework.BaseUCom (expTopIdxVMul wEmax wMmax bits Le + scratch))
    (φ_twin : Matrix (Fin (2 ^ (expTopIdxVMul wEmax wMmax bits Le + scratch))) (Fin 1) ℂ)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax) (hw1 : 2 ^ wEmax ≤ bits)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le
        ≤ expTopIdxVMul wEmax wMmax bits Le + scratch)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX →
        prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (h_init : FormalRV.Framework.uc_eval initGate
          * basis0 (expTopIdxVMul wEmax wMmax bits Le + scratch)
        = kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch))
    (h_post : FormalRV.Framework.uc_eval U_post
          * (FormalRV.Framework.uc_eval
              (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le + scratch)
                (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                  wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
            * kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch))
        = φ_twin) :
    c_eval
        (Com.useq (Com.useq
          (Com.embedU initGate)
          (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
            (expTopIdxVMul wEmax wMmax bits Le + scratch) wEmax wMmax bits N wY wX nX nY
            g ginv y_inv y_inv_inv))
          (Com.embedU U_post))
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (basis0 (expTopIdxVMul wEmax wMmax bits Le + scratch)))
      = FormalRV.Shor.MeasuredQPE.pureDensity φ_twin := by
  rw [c_eval_useq, c_eval_useq,
      FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity]
  unfold SQIRPort.uc_eval
  rw [h_init,
      measuredUnarySplitPCOracle_stage_push wEmax wMmax bits Le N cm scratch wY wX nX nY g ginv y_inv y_inv_inv
        w gSchedule c hwEM hb1 hwMmax hw1 hdim hwk hkfit,
      FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity]
  unfold SQIRPort.uc_eval
  rw [h_post]

set_option maxHeartbeats 4000000 in
/-- **★ D5′ — THE PC PIPELINE CHANNEL = `pureDensity (colReindex phiTwin)`.**  A VERBATIM
    copy of `measuredUnaryPipeline_channel` (D5), swapping only the reduction
    (`measuredUnary_pipeline_channel_reduction → D4′
    measuredUnarySplitPC_pipeline_channel_reduction`) and
    `measuredUnaryPipeline → measuredUnaryPipelineSplitPC`.  The `h_init` / `h_post` terms
    are IDENTICAL (same twin `…BennettRev`, same init gate, same `U_post`), so the
    conclusion is the SAME `pureDensity (colReindex (…).symm (phiTwin …))` — the SAME
    `phiTwin` as the flat pipeline, so the Gap A factoring transports.  The extra
    hypothesis over the flat channel is `2^wEmax ≤ cm + rest` (paper `√(2^g) ≤ n`;
    `2^wEmax = 32 ≤ cm + rest` at RSA-2048). -/
theorem measuredUnaryPipelineSplitPC_channel
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hw1 : 2 ^ wEmax ≤ cm + rest) :
    FormalRV.Framework.BaseCom.c_eval (measuredUnaryPipelineSplitPC S wEmax wMmax cm rest ginv y_inv_inv params)
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest))))
      = FormalRV.Shor.MeasuredQPE.pureDensity
          (colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
            (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)) := by
  have hwEmax := params.hwEmax
  have hb1 : 1 ≤ cm + rest := by have := params.hcm; omega
  have hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m :=
    prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ :=
    prefixW_widthsOf S.ℓ wEmax hwEmax
  have hwk : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < numWindows S.ℓ wEmax
    · rw [if_pos hkn]; exact (widthsOf_pos_le S.ℓ wEmax hwEmax k hkn).2
    · rw [if_neg hkn]
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - numWindows S.ℓ wEmax) (by omega)).2
  have hkfit : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)) k
        + concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k
        ≤ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) := by
    intro k hk
    rw [← FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_succ]
    calc prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)) (k + 1)
        ≤ prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
            (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) :=
          FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_mono _ (by omega)
      _ = prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) :=
          FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_concat_high (widthsOf S.ℓ wEmax)
            (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (numWindows (S.ℓ + S.m) wEmax)
  -- The flat pipeline channel (D5) = `pureDensity (colReindex … phiTwin)`; both pipelines share
  -- init / U_post, and the PC oracle stage-push (D2′) EQUALS the flat one (D2) — the SAME twin.  So the
  -- PC pipeline c_eval EQUALS the flat pipeline c_eval, and we close with the flat channel (D5).  The
  -- oracle-stage equality is exactly the fold-congruence on the init-image (`h_init`).
  have h_init :
      FormalRV.Framework.uc_eval
          (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
            (1 + 2 * (wEmax + wMmax) + (cm + rest))
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
            (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
            (by
              have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
              have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
              have hb := params.hbudget
              have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
              omega)
            (by unfold totalTC eBaseDefaultVMul; omega))
        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
              + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
            + 2 * (cm + rest))
      = kron_vec (foldIdealStateAtMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            S.N cm (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0)
          (basis0 (2 * (cm + rest))) := by
    rw [FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.foldIdealStateAtMul_ehInput_eq_initState
          wEmax wMmax (cm + rest)
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.N cm S.ℓ S.m S.g S.y_inv
          S.h_ℓ hA hB]
    exact FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.uc_eval_ehTwoBaseAtMulInitGateWithScratch
      wEmax wMmax cm rest S.N (1 + 2 * (wEmax + wMmax) + (cm + rest))
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
      params.hcm (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
      (by
        have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
        have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
        have hb := params.hbudget
        have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
        omega)
      (by rw [hA, hB]; have := S.h_ℓ; omega)
      (by unfold eBaseDefaultVMul; omega)
      (by unfold totalTC eBaseDefaultVMul; omega)
  -- ── h_post: SAME twin `…BennettRev`, SAME `U_post` (VERBATIM from the flat D5) ──
  set fold := foldIdealStateAtMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) S.N cm
      (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0 with hfold
  set oracleBR := ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax (cm + rest) S.N
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv with horacleBR
  have hwtBR : UCom.WellTyped (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
      (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR) :=
    FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped _ _
      (FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld.ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped
        wEmax wMmax (cm + rest) S.N
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
        (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax
        (fun k hk => hwk k hk)
        (fun k hk => hkfit k hk) (le_refl _))
  set A := uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR) * fold with hAdef
  have hOracleKron :
      uc_eval (FormalRV.SQIRPort.map_qubits (fun q => q)
            (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR)
          : BaseUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              + 2 * (cm + rest)))
          * (kron_vec fold (basis0 (2 * (cm + rest))))
        = kron_vec A (basis0 (2 * (cm + rest))) := by
    rw [hAdef, FormalRV.SQIRPort.uc_eval_control_register_circuit_kron_vec _ hwtBR fold (basis0 (2 * (cm + rest)))]
  have hSwap :
      uc_eval (FormalRV.SQIRPort.map_qubits (fun q => q)
            (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
              (FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.swapGateVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))))
          * (kron_vec A (basis0 (2 * (cm + rest))))
        = FormalRV.Shor.GidneyInPlace.ApproxOp.permState
            (FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.liftPermLowFix
              (cosetBandSwapVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
            (kron_vec A (basis0 (2 * (cm + rest)))) :=
    (FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted
      wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      (2 * (cm + rest)) A (basis0 (2 * (cm + rest)))).symm
  have hphi : phiTwin S wEmax wMmax cm rest ginv y_inv_inv params
      = uc_eval (UCom.seq
            (FormalRV.SQIRPort.map_qubits (fun q => q)
              (FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.flatControlBitReverse
                (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                (eBaseDefaultVMul wEmax wMmax (cm + rest))))
            (FormalRV.SQIRPort.map_qubits (fun q => q)
              (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT
                (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                (eBaseDefaultVMul wEmax wMmax (cm + rest)))))
          * colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))
            (FormalRV.Shor.GidneyInPlace.ApproxOp.permState
              (FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.liftPermLowFix
                (cosetBandSwapVMul wEmax wMmax (cm + rest)
                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
              (uc_eval (FormalRV.SQIRPort.map_qubits (fun q => q)
                    (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR))
                * kron_vec fold (basis0 (2 * (cm + rest))))) := by
    unfold phiTwin
    rw [← horacleBR, h_init, uc_eval_seq]
    exact (Matrix.mul_assoc _ _ _).symm
  have hOracleFull :
      uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)) oracleBR)
          * kron_vec fold (basis0 (2 * (cm + rest)))
        = kron_vec A (basis0 (2 * (cm + rest))) := by
    rw [← FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline.uc_eval_map_qubits_id_toUCom_eq
          (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
          (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)) oracleBR]
    exact hOracleKron
  have h_post :
      uc_eval (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))
        * (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              + 2 * (cm + rest)) oracleBR)
            * kron_vec fold (basis0 (2 * (cm + rest))))
      = colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
          (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params) := by
    have hInner :
        uc_eval (FormalRV.SQIRPort.map_qubits (fun q => q)
              (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                (FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.swapGateVMul wEmax wMmax (cm + rest)
                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))))
            * (kron_vec A (basis0 (2 * (cm + rest))))
          = FormalRV.Shor.GidneyInPlace.ApproxOp.permState
              (FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.liftPermLowFix
                (cosetBandSwapVMul wEmax wMmax (cm + rest)
                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
              (uc_eval (FormalRV.SQIRPort.map_qubits (fun q => q)
                    (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR))
                * kron_vec fold (basis0 (2 * (cm + rest)))) :=
      hSwap.trans (congrArg _ hOracleKron.symm)
    rw [hOracleFull, FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.uc_eval_U_post_action, hphi]
    exact congrArg _ (congrArg _ (congrArg _ hInner))
  -- assemble the PC channel via the PC reduction (D4′), fed the SAME h_init / h_post as the flat D5.
  unfold measuredUnaryPipelineSplitPC
  exact measuredUnarySplitPC_pipeline_channel_reduction wEmax wMmax (cm + rest)
    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
      + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
    S.N cm (2 * (cm + rest)) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
    (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) _ _ _
    (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax hw1
    (by
      have hspan : cuccaroAdder.span (cm + rest) = 2 * (cm + rest) + 1 := rfl
      unfold expTopIdxVMul; omega)
    hwk hkfit h_init h_post

/-! ## §7. PART 1 — the PC object's own Born prob `P_meas_PC` and the Gap A FACTORING transport. -/

/-- The PAPER-CONSISTENT (zero-ancilla) measured object's OWN Born probability, indexed by
    the REGISTER outcome `x` — the PC analogue of `P_meas`: at a good outcome `x`, the
    measured density `partialMeasDensity` of `c_eval (measuredUnaryPipelineSplitPC S …)
    (pureDensity (basis0 …))` at the canonical joint control `pairIdx x`; `0` off good
    outcomes.  SAME index shape as `P_meas` / `P_phys`. -/
noncomputable def P_meas_PC (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
    partialMeasDensity
      (2 ^ (prefixW wX nX + prefixW wY nY)) (pairIdx S wX wY nX nY hA hB (x : ℕ) hx).val
      (FormalRV.Framework.BaseCom.c_eval
        (measuredUnaryPipelineSplitPC S wEmax wMmax cm rest ginv y_inv_inv params)
        (pureDensity
          (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)))))
  else 0

/-- **★★★ PART 1 — `P_meas_PC = P_meas` (per control).**  For each register outcome `x`,
    the PC object's OWN Born prob EQUALS the flat measured object's Born prob — because the
    PC pipeline channel (D5′) EQUALS the flat measured pipeline channel (SAME `phiTwin`).
    Proven by (channel: `measuredUnaryPipelineSplitPC_channel` vs
    `measuredUnaryPipeline_channel`) → SAME `pureDensity (colReindex phiTwin)` output → SAME
    marginal.  The extra hypothesis is `2^wEmax ≤ cm + rest` (paper `√(2^g) ≤ n`). -/
theorem P_meas_PC_eq_P_meas
    (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hw1 : 2 ^ wEmax ≤ cm + rest)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) :
    P_meas_PC S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB
      = P_meas S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB := by
  subst hwX hwY hnXeq hnYeq
  funext x
  unfold P_meas_PC P_meas
  by_cases hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hx, dif_pos hx,
        measuredUnaryPipelineSplitPC_channel S wEmax wMmax cm rest ginv y_inv_inv params hw1,
        FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline.measuredUnaryPipeline_channel
          S wEmax wMmax cm rest ginv y_inv_inv params]
  · rw [dif_neg hx, dif_neg hx]

/-- **★★★★ PART 1 (FACTORING) — THE FULL PAPER-CONSISTENT (ZERO-ANCILLA) FROM-|0…0⟩
    FACTORING END-TO-END on the PC object.**  The Gap A `FULL` theorem
    (`ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`) transported VERBATIM onto the
    PAPER-CONSISTENT select-swap (zero extra ancillae) measured object `P := P_meas_PC` /
    circuit `measuredUnaryPipelineSplitPC S …`, via `P_meas_PC_eq_P_meas` (the SAME-`phiTwin`
    channel weld):
      (i)   the `s`-run separating QUANTUM success mass ≥ `(1/2)(1/8)^s − s·dev`;
      (ii)  the mass is strictly positive;
      (iii) the expected-shots law `E(shots) = (s+1)/((1 − P_deviant)·0.99)`;
      (iv)  the REAL classical EH lattice recovery + the deterministic RSA factor extraction.
    Rests on `EHNoWrap` (sole analytic gap) + the SAME mechanical/regime/RSA side-conditions
    Gap A carries + `2^wEmax ≤ cm + rest` (paper `√(2^g) ≤ n`).  NO new assumption, NO A2. -/
theorem ehMul_measuredUnarySplitPC_from_zero_factors_end_to_end_FULL
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hw1 : 2 ^ wEmax ≤ cm + rest)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := P_meas_PC S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  -- the Gap A FULL theorem on the FLAT measured object `P_meas`.
  have hflat := ehMul_measuredUnary_from_zero_factors_end_to_end_FULL S wEmax wMmax cm rest restDim
    wY wX nX nY w numWin ginv y_inv_inv s P_deviant params hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi
    hwC hbudget hle hfit0 hfitAll hfitT hwX hwY hnXeq hnYeq hcmpos hN hbudget2 hdim hstc hA hB ht hw
    hbits hN2 hmass hnw hs hregime hcm a b' hab hd hNfac
  -- weld `P = P_meas_PC = P_meas` (SAME-phiTwin channel weld, D5′ = D5).
  have hPeq : P = P_meas S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB :=
    P_meas_PC_eq_P_meas S wEmax wMmax cm rest wY wX nX nY ginv y_inv_inv params
      hwX hwY hnXeq hnYeq hw1 hA hB
  rw [hPeq]
  exact hflat

/-! ## §8. PART 2 — the CANONICAL `comRVecP componentwiseUpper` √-COUNT on the LITERAL PC oracle.

The KEY contrast with `EHMeasuredUnaryResourceVector.lean` (which uses the DEFAULT
`.staticProgram` policy and finds a `2^bits` static-tree blow-up): under the
`.componentwiseUpper` (one-runtime-path) policy the `meas` node combines its two branches
by componentwise-`max`; on the PC release's UNIFORM measurement tree (every branch ends in
the SAME `phaseupPos` leaf) the max of the two equal branches is ONE leaf, so the release's
`.t` is `1×` the leaf, NOT `2^bits×`.  AND the PC leaf is the SPLIT `phaseupPos`
(`= 2·14(2^w1−1) + 14(2^w2−1)` literal T = `7·(4(2^w1−1)+2(2^w2−1))` Toffoli), the PAPER
√-fixup.  So the per-lookup Toffoli is the paper `(2^(wE+wM)−1) + 2·bits + (4(2^w1−1)+2(2^w2−1))`
(5305 at RSA-2048), and the whole oracle folds it over the `(nY+nX)·2·mulNumWin` lookups. -/

/-- **The Gray-walk read's literal `.t`** = `14·(2^d − 1)`, table-INDEPENDENT.  Each internal
    node fires one ENTER Toffoli (`CCX`, 7) + one EXIT Toffoli (`CCX`, 7) = 14 T; the `X`/`CX`
    are T-free; the leaf `cx_gates_from_indices` (CNOT cascade) is T-free.  Mirror of
    `EHMeasuredUnaryResourceVector.tGateCount_phaseWalk`. -/
theorem tcount_grayWalk (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    ∀ (d i parent vPrefix : Nat),
      Gate.tcount (grayWalk pos W T d i parent vPrefix) = 14 * (2 ^ d - 1) := by
  intro d
  induction d with
  | zero =>
      intro i parent vPrefix
      show Gate.tcount (cx_gates_from_indices parent (wordCnotsAt pos W (T vPrefix))) = _
      rw [tcount_cx_gates_zero]; norm_num
  | succ d ih =>
      intro i parent vPrefix
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      show Gate.tcount (Gate.seq (Gate.seq (Gate.seq (Gate.seq (Gate.seq (Gate.seq
        (Gate.X (ulookup_address_idx i))
        (Gate.CCX parent (ulookup_address_idx i) (ulookup_and_idx i)))
        (Gate.X (ulookup_address_idx i)))
        (grayWalk pos W T d (i + 1) (ulookup_and_idx i) vPrefix))
        (Gate.CX parent (ulookup_and_idx i)))
        (grayWalk pos W T d (i + 1) (ulookup_and_idx i) (vPrefix + 2 ^ i)))
        (Gate.CCX parent (ulookup_address_idx i) (ulookup_and_idx i))) = _
      simp only [Gate.tcount]
      rw [ih (i + 1) (ulookup_and_idx i) vPrefix, ih (i + 1) (ulookup_and_idx i) (vPrefix + 2 ^ i)]
      rw [pow_succ]; omega

/-- **The `posSel` one-hot read's literal `.t`** = `14·(2^w1 − 1)` (Gray-walk over `w1` hi
    bits).  Instance of `tcount_grayWalk` at `d = w1`. -/
theorem tcount_oneHotReadPos (w1 w2 : Nat) (posSel : Nat → Nat) :
    Gate.tcount (oneHotReadPos w1 w2 posSel) = 14 * (2 ^ w1 - 1) := by
  show Gate.tcount (grayWalk posSel (2 ^ w1) (FormalRV.Shor.SplitPhaseFixup.oneHotTable w2) w1 w2
    ulookup_ctrl_idx 0) = _
  exact tcount_grayWalk posSel (2 ^ w1) (FormalRV.Shor.SplitPhaseFixup.oneHotTable w2) w1 w2 _ _

/-- **The CZ-leaf walk's literal `.t`** = `14·(2^d − 1)`, table-INDEPENDENT (each internal
    node = one ENTER `enterSeg` Toffoli + one EXIT `CCX` = 14 T; the `CX`/`CZ`/`ID` leaves are
    Clifford, T-free).  Same recurrence as `tGateCount_phaseWalk`. -/
theorem tGateCount_czPhaseWalkPos (dim : Nat) (F : Nat → Bool) (w2 : Nat)
    (posSel : Nat → Nat) (nH : Nat) :
    ∀ (d i parent vPrefix : Nat),
      tGateCount (czPhaseWalkPos dim F w2 posSel nH d i parent vPrefix) = 14 * (2 ^ d - 1) := by
  intro d
  induction d with
  | zero =>
      intro i parent vPrefix
      -- leaf: `czRowPos` is a CZ/ID cascade (Clifford), T-free.
      show tGateCount (czRowPos dim parent posSel (fun h => F (h * 2 ^ w2 + vPrefix)) nH) = _
      have hrow : ∀ (m : Nat), tGateCount (czRowPos dim parent posSel
          (fun h => F (h * 2 ^ w2 + vPrefix)) m) = 0 := by
        intro m
        induction m with
        | zero => show tGateCount (BaseUCom.ID 0) = 0
                  rw [BaseUCom.ID]
                  simp only [tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG, or_self, if_false]
        | succ m ihm =>
            show tGateCount (UCom.seq (czRowPos dim parent posSel (fun h => F (h * 2 ^ w2 + vPrefix)) m)
              (if F (m * 2 ^ w2 + vPrefix) then BaseUCom.CZ parent (posSel m) else BaseUCom.ID 0)) = 0
            have hleaf : tGateCount (dim := dim)
                (if F (m * 2 ^ w2 + vPrefix) then BaseUCom.CZ parent (posSel m) else BaseUCom.ID 0) = 0 := by
              split
              · rw [BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT]
                simp only [tGateCount,
                  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_T,
                  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_TDAG,
                  or_self, if_false]
              · rw [BaseUCom.ID]
                simp only [tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG, or_self, if_false]
            simp only [tGateCount, ihm, hleaf]
      rw [hrow nH]; simp
  | succ d ih =>
      intro i parent vPrefix
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      show tGateCount (UCom.seq (UCom.seq (UCom.seq (UCom.seq
        (Gate.toUCom dim (enterSeg i parent))
        (czPhaseWalkPos dim F w2 posSel nH d (i + 1) (ulookup_and_idx i) vPrefix))
        (Gate.toUCom dim (Gate.CX parent (ulookup_and_idx i))))
        (czPhaseWalkPos dim F w2 posSel nH d (i + 1) (ulookup_and_idx i) (vPrefix + 2 ^ i)))
        (Gate.toUCom dim (Gate.CCX parent (ulookup_address_idx i) (ulookup_and_idx i)))) = _
      simp only [tGateCount]
      rw [ih (i + 1) (ulookup_and_idx i) vPrefix, ih (i + 1) (ulookup_and_idx i) (vPrefix + 2 ^ i),
          tGateCount_toUCom, tGateCount_toUCom, tGateCount_toUCom]
      simp only [enterSeg, Gate.tcount]
      rw [pow_succ]; omega

/-- **The PC split √-fixup `phaseupPos`'s literal `.t`** = `2·14(2^w1 − 1) + 14(2^w2 − 1)`
    = `7·(4(2^w1 − 1) + 2(2^w2 − 1))` — the PAPER SPLIT √-fixup Toffoli, table-INDEPENDENT.
    `phaseupPos = oneHotReadPos ; czPhaseLoLookupPos ; oneHotReadPos`, so the two `w1`-Gray
    one-hot reads (`14(2^w1−1)` each) + the `w2` CZ-leaf walk (`14(2^w2−1)`). -/
theorem tGateCount_phaseupPos (dim : Nat) (F : Nat → Bool) (w1 w2 : Nat) (posSel : Nat → Nat) :
    tGateCount (phaseupPos dim F w1 w2 posSel)
      = 2 * (14 * (2 ^ w1 - 1)) + 14 * (2 ^ w2 - 1) := by
  show tGateCount (UCom.seq (UCom.seq
    (Gate.toUCom dim (oneHotReadPos w1 w2 posSel))
    (czPhaseLoLookupPos dim F w1 w2 posSel))
    (Gate.toUCom dim (oneHotReadPos w1 w2 posSel))) = _
  show tGateCount (Gate.toUCom dim (oneHotReadPos w1 w2 posSel))
      + tGateCount (czPhaseLoLookupPos dim F w1 w2 posSel)
      + tGateCount (Gate.toUCom dim (oneHotReadPos w1 w2 posSel)) = _
  have hoh : tGateCount (Gate.toUCom dim (oneHotReadPos w1 w2 posSel)) = 14 * (2 ^ w1 - 1) := by
    rw [tGateCount_toUCom]; exact tcount_oneHotReadPos w1 w2 posSel
  have hcz : tGateCount (czPhaseLoLookupPos dim F w1 w2 posSel) = 14 * (2 ^ w2 - 1) := by
    show tGateCount (czPhaseWalkPos dim F w2 posSel (2 ^ w1) w2 0 ulookup_ctrl_idx 0) = _
    exact tGateCount_czPhaseWalkPos dim F w2 posSel (2 ^ w1) w2 0 ulookup_ctrl_idx 0
  rw [hoh, hcz]; ring

/-! ## §8b. PART 2 — the componentwiseUpper `.t` of the PC √-release (max collapses the tree). -/

/-- The PC split √-fixup Toffoli, the PAPER √-fixup count. -/
def perLookupPCFixupToffoli (w1 w2 : Nat) : Nat := 4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)

/-- **★ THE MAX-COLLAPSE.**  Under the `.componentwiseUpper` (one-runtime-path) policy, the
    PC √-release `sharedRelAuxSplitPC`'s `.t` is the SINGLE leaf `phaseupPos` `.t`
    (`= 7·perLookupPCFixupToffoli`), for EVERY depth `k` and outcome record `m` — the meas
    node takes `Nat.max` of its two branches, and by induction both branches have the SAME
    (table-independent) leaf `.t`, so the max is ONE leaf.  This is the KEY contrast with the
    `.staticProgram` policy's `2^bits`-branch static-tree blow-up. -/
theorem comRVecCU_t_sharedRelAuxSplitPC (dim : Nat) (pos : Nat → Nat) (w1 w2 W : Nat) (T : Nat → Nat) :
    ∀ (k : Nat) (m : Nat → Bool),
      (comRVecComponentwiseUpper
        (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC
          dim pos w1 w2 W T k m)).t = 7 * perLookupPCFixupToffoli w1 w2 := by
  intro k
  induction k with
  | zero =>
      intro m
      show (comRVecComponentwiseUpper (Com.embedU
        (phaseupPos dim (FormalRV.Shor.MeasuredBabbushLookupAddShared.combinedPhaseF W T m) w1 w2 pos))).t = _
      rw [comRVecComponentwiseUpper_embedU]
      show tGateCount (phaseupPos dim _ w1 w2 pos) = _
      rw [tGateCount_phaseupPos]; unfold perLookupPCFixupToffoli; ring
  | succ k ih =>
      intro m
      show (comRVecComponentwiseUpper (Com.useq (Com.embedU (BaseUCom.H (pos k)))
        (Com.meas (pos k)
          (Com.useq (Com.embedU (BaseUCom.X (pos k)))
            (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC
              dim pos w1 w2 W T k (Function.update m k true)))
          (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC
            dim pos w1 w2 W T k (Function.update m k false))))).t = _
      rw [comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_meas, comRVecComponentwiseUpper_embedU]
      show (uRVec (BaseUCom.H (pos k))).t
          + Nat.max ((comRVecComponentwiseUpper (Com.useq (Com.embedU (BaseUCom.X (pos k)))
              (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC
                dim pos w1 w2 W T k (Function.update m k true)))).t)
            ((comRVecComponentwiseUpper
              (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC
                dim pos w1 w2 W T k (Function.update m k false))).t) = _
      rw [comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_embedU]
      show (uRVec (BaseUCom.H (pos k))).t
          + Nat.max ((uRVec (BaseUCom.X (pos k))).t
              + (comRVecComponentwiseUpper
                (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC
                  dim pos w1 w2 W T k (Function.update m k true))).t)
            ((comRVecComponentwiseUpper
              (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC
                dim pos w1 w2 W T k (Function.update m k false))).t) = _
      rw [ih (Function.update m k true), ih (Function.update m k false)]
      have hH : (uRVec (BaseUCom.H (pos k) : BaseUCom dim)).t = 0 := by
        show tGateCount (BaseUCom.H (pos k) : BaseUCom dim) = 0
        rw [BaseUCom.H]
        simp only [tGateCount, FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_T,
          FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_TDAG, or_self, if_false]
      have hX : (uRVec (BaseUCom.X (pos k) : BaseUCom dim)).t = 0 := by
        show tGateCount (BaseUCom.X (pos k) : BaseUCom dim) = 0
        rw [BaseUCom.X]
        simp only [tGateCount, U_X_ne_U_T, U_X_ne_U_TDAG, or_self, if_false]
      rw [hH, hX]; simp

/-- **★ D-count — the PC √-release's componentwiseUpper `.t`** = ONE leaf (top instance at
    `k = W`, `m ≡ false`). -/
theorem comRVecCU_t_sharedWordReleaseSplitPC (dim : Nat) (pos : Nat → Nat) (w1 w2 W : Nat) (T : Nat → Nat) :
    (comRVecComponentwiseUpper
      (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedWordReleaseSplitPC
        dim pos w1 w2 W T)).t = 7 * perLookupPCFixupToffoli w1 w2 :=
  comRVecCU_t_sharedRelAuxSplitPC dim pos w1 w2 W T W (fun _ => false)

/-! ## §8c. PART 2 — the coherent read's componentwiseUpper `.t` (meas branches Clifford). -/

/-- Gidney's AND-uncompute has `.t = 0` under `.componentwiseUpper`: its meas node combines
    the Clifford `CZ;X` branch (t=0) and the `cskip` branch (t=0), so `max 0 0 = 0`. -/
theorem comRVecCU_t_measANDUncompute (dim a b c : Nat) :
    (comRVecComponentwiseUpper
      (FormalRV.Shor.MeasuredANDUncompute.measANDUncompute dim a b c)).t = 0 := by
  show (comRVecComponentwiseUpper (Com.useq (Com.embedU (BaseUCom.H c))
    (Com.meas c
      (Com.useq (Com.embedU (BaseUCom.CZ a b)) (Com.embedU (BaseUCom.X c)))
      Com.cskip))).t = 0
  rw [comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_meas, comRVecComponentwiseUpper_embedU,
      comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_embedU, comRVecComponentwiseUpper_embedU]
  show (uRVec (BaseUCom.H c : BaseUCom dim)).t
      + Nat.max ((uRVec (BaseUCom.CZ a b : BaseUCom dim)).t + (uRVec (BaseUCom.X c : BaseUCom dim)).t)
          ((comRVecComponentwiseUpper (Com.cskip : BaseCom dim)).t) = 0
  have hH : (uRVec (BaseUCom.H c : BaseUCom dim)).t = 0 := by
    show tGateCount (BaseUCom.H c : BaseUCom dim) = 0; rw [BaseUCom.H]
    simp only [tGateCount, FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_T,
      FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_TDAG, or_self, if_false]
  have hX : (uRVec (BaseUCom.X c : BaseUCom dim)).t = 0 := by
    show tGateCount (BaseUCom.X c : BaseUCom dim) = 0; rw [BaseUCom.X]
    simp only [tGateCount, U_X_ne_U_T, U_X_ne_U_TDAG, or_self, if_false]
  have hCZ : (uRVec (BaseUCom.CZ a b : BaseUCom dim)).t = 0 := by
    show tGateCount (BaseUCom.CZ a b : BaseUCom dim) = 0; rw [BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT]
    simp only [tGateCount, FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_T,
      FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.U_H_ne_U_TDAG, or_self, if_false]
  have hskip : (comRVecComponentwiseUpper (Com.cskip : BaseCom dim)).t = 0 := rfl
  rw [hH, hX, hCZ, hskip]; simp

/-- **The coherent QROM read's componentwiseUpper `.t`** = `7·(2^d − 1)` — the SAME as the
    static `.t`, because every meas node (in `measANDUncompute`) has BOTH branches Clifford, so
    the `max` and the sum agree at 0.  The `CCX` per level carries 7; the two subtrees are
    SEQUENCED (`useq` → summed, not `meas` → maxed).  Mirror of `comT_unaryQROMPosCoh`. -/
theorem comRVecCU_t_unaryQROMPosCoh (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    ∀ (d ctrl base : Nat),
      (comRVecComponentwiseUpper
        (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh dim aIdx cIdx pos W T d ctrl base)).t
        = 7 * (2 ^ d - 1) := by
  intro d
  induction d with
  | zero =>
      intro ctrl base
      show (comRVecComponentwiseUpper (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base)))))).t = _
      rw [comRVecComponentwiseUpper_embedU]
      show (uRVec (Gate.toUCom dim (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))))).t = _
      rw [uRVec_toUCom_t]
      have hCT : ∀ (c : Nat) (xs : List Nat),
          FormalRV.Resource.countToffoli (cx_gates_from_indices c xs) = 0 := by
        intro c xs
        induction xs with
        | nil => rfl
        | cons t rest ih =>
            show FormalRV.Resource.countToffoli
              (Gate.seq (cx_gates_from_indices c rest) (Gate.CX c t)) = 0
            simp only [FormalRV.Resource.countToffoli, ih]
      rw [hCT]; norm_num
  | succ d ih =>
      intro ctrl base
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      show (comRVecComponentwiseUpper (Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (FormalRV.Shor.MeasuredANDUncompute.measANDUncompute dim ctrl (aIdx d) (cIdx d)))).t = _
      simp only [comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_embedU, RVec.add_t]
      rw [comRVecCU_t_measANDUncompute,
          ih (cIdx d) (base + 2 ^ d), ih (cIdx d) base]
      have hCCX : (uRVec (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d)))).t = 7 := by
        rw [uRVec_toUCom_t]; show 7 * FormalRV.Resource.countToffoli (Gate.CCX ctrl (aIdx d) (cIdx d)) = 7
        simp only [FormalRV.Resource.countToffoli]
      have hCX : (uRVec (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))).t = 0 := by
        rw [uRVec_toUCom_t]; show 7 * FormalRV.Resource.countToffoli (Gate.CX ctrl (cIdx d)) = 0
        simp only [FormalRV.Resource.countToffoli]
      rw [hCCX, hCX]
      rw [pow_succ]; omega

/-- **The coherent Babbush read's componentwiseUpper `.t`** = `7·(2^w − 1)`. -/
theorem comRVecCU_t_babbushReadInPlaceCoh (dim w : Nat) (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    (comRVecComponentwiseUpper (babbushReadInPlaceCoh dim w pos W T)).t = 7 * (2 ^ w - 1) :=
  comRVecCU_t_unaryQROMPosCoh dim ulookup_address_idx ulookup_and_idx pos W T w ulookup_ctrl_idx 0

/-! ## §8d. PART 2 — the ORACLE-LEVEL canonical count fold (step → pass → in-place → rung
    → two-base PC oracle), summing the per-leaf `.componentwiseUpper .t` facts up the object. -/

/-- **The cuccaro adder's `.componentwiseUpper .t`** = `14·bits` (`= 7·2·bits` Toffoli).
    `embedU (toUCom cuccaro)`, so `.t = uRVec(toUCom cuccaro).t = tGateCount = tcount = 14·bits`. -/
theorem comRVecCU_t_cuccaroEmbed (dim bits q_start : Nat) :
    (comRVecComponentwiseUpper
      (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start)))).t = 14 * bits := by
  rw [comRVecComponentwiseUpper_embedU]
  show tGateCount (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start)) = _
  rw [tGateCount_toUCom, tcount_cuccaro_n_bit_adder_full]

/-- **The PC middle gadget `measuredLookupAddUnarySplitPC`'s `.componentwiseUpper .t`** =
    `7·(2^(w1+w2)−1) + 14·bits + 7·perLookupPCFixupToffoli w1 w2` — the per-lookup Toffoli×7:
    (read `2^(w1+w2)−1`) + (cuccaro add `2·bits`) + (PC √-release `perLookupPCFixupToffoli`). -/
theorem comRVecCU_t_measuredLookupAddUnarySplitPC
    (w1 w2 bits q_start : Nat) (T : Nat → Nat) (dim : Nat) :
    (comRVecComponentwiseUpper (measuredLookupAddUnarySplitPC w1 w2 bits q_start T dim)).t
      = 7 * (2 ^ (w1 + w2) - 1) + 14 * bits + 7 * perLookupPCFixupToffoli w1 w2 := by
  unfold measuredLookupAddUnarySplitPC
  rw [comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_useq, RVec.add_t, RVec.add_t,
      comRVecCU_t_babbushReadInPlaceCoh, comRVecCU_t_cuccaroEmbed,
      comRVecCU_t_sharedWordReleaseSplitPC]

/-- **The PC window STEP's `.componentwiseUpper .t`** = the middle gadget's `.t` — the four
    copy layers are `embedU (toUCom copyWindowAt)` (Clifford CX/X, `.t = 0`), so the step's
    entire `.t` is carried by `measuredLookupAddUnarySplitPC`. Table/width-INDEPENDENT: it
    does NOT depend on `wk`/`wMj`/the copy bases. -/
theorem comRVecCU_t_expWindowStepOfAtMulMeasuredUnarySplitPC
    (dim wEmax wMmax wk wMj bits q_start w1 w2 yBase eBase eOff jOff : Nat) (T : Nat → Nat) :
    (comRVecComponentwiseUpper (expWindowStepOfAtMulMeasuredUnarySplitPC dim wEmax wMmax wk wMj
      bits q_start w1 w2 yBase eBase eOff jOff T)).t
      = 7 * (2 ^ (w1 + w2) - 1) + 14 * bits + 7 * perLookupPCFixupToffoli w1 w2 := by
  unfold expWindowStepOfAtMulMeasuredUnarySplitPC
  -- copyWindowAt is a CX/X (Clifford) gate: its `uRVec(toUCom …).t = 7·countToffoli = 0`.
  have hcopy : ∀ (a b c d : Nat),
      (comRVecComponentwiseUpper (Com.embedU (Gate.toUCom dim (copyWindowAt a b c d)))).t = 0 := by
    intro a b c d
    rw [comRVecComponentwiseUpper_embedU]
    show tGateCount (Gate.toUCom dim (copyWindowAt a b c d)) = 0
    rw [tGateCount_toUCom]
    -- copyWindowAt is built from CX gates only: tcount = 0.
    rw [copyWindowAt,
        FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
          (fun i => Gate.CX (b + c * a + i) (ulookup_address_idx (d + i))) 0 (fun _ => rfl)]
    simp [Gate.tcount]
  simp only [comRVecComponentwiseUpper_useq, RVec.add_t, hcopy,
    comRVecCU_t_measuredLookupAddUnarySplitPC, Nat.add_zero, Nat.zero_add]

/-- **`.componentwiseUpper .t` distributes over a `List.foldl` of `Com.useq` with an
    `embedU (toUCom I)` seed** into a `List.sum` of the per-body `.t` — the generic engine
    for the pass/rung folds. -/
theorem comRVecCU_t_useq_foldl (dim : Nat) (L : List Nat) (body : Nat → BaseCom dim) :
    (comRVecComponentwiseUpper
      (L.foldl (fun G j => Com.useq G (body j)) (Com.embedU (Gate.toUCom dim Gate.I)))).t
      = (L.map (fun j => (comRVecComponentwiseUpper (body j)).t)).sum := by
  have hseed : (comRVecComponentwiseUpper (Com.embedU (Gate.toUCom dim Gate.I) : BaseCom dim)).t = 0 := by
    rw [comRVecComponentwiseUpper_embedU]
    show tGateCount (Gate.toUCom dim Gate.I : BaseUCom dim) = 0
    rw [tGateCount_toUCom]; rfl
  -- generalise the accumulator; prove for an arbitrary starting `BaseCom` `G0`.
  suffices h : ∀ (G0 : BaseCom dim),
      (comRVecComponentwiseUpper (L.foldl (fun G j => Com.useq G (body j)) G0)).t
        = (comRVecComponentwiseUpper G0).t
          + (L.map (fun j => (comRVecComponentwiseUpper (body j)).t)).sum by
    rw [h, hseed, Nat.zero_add]
  intro G0
  induction L generalizing G0 with
  | nil => simp
  | cons j rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (Com.useq G0 (body j)), comRVecComponentwiseUpper_useq, RVec.add_t]
      ring

/-- **`.componentwiseUpper .t` of a `Com.useq`-`foldl` over `List.range n` whose body has a
    CONSTANT `.t`** = `n · C` — the specialised engine for the pass/rung folds where each
    step's `.t` is width-independent. -/
theorem comRVecCU_t_useq_foldl_const (dim n C : Nat) (body : Nat → BaseCom dim)
    (hbody : ∀ j, (comRVecComponentwiseUpper (body j)).t = C) :
    (comRVecComponentwiseUpper
      ((List.range n).foldl (fun G j => Com.useq G (body j))
        (Com.embedU (Gate.toUCom dim Gate.I)))).t = n * C := by
  rw [comRVecCU_t_useq_foldl]
  have hrepl : (List.range n).map (fun j => (comRVecComponentwiseUpper (body j)).t)
      = List.replicate n C := by
    rw [show (fun j => (comRVecComponentwiseUpper (body j)).t) = (fun _ => C) from
        funext (fun j => hbody j)]
    rw [List.map_const', List.length_range]
  rw [hrepl, List.sum_replicate, smul_eq_mul]

/-- **The PC window-PASS's `.componentwiseUpper .t`** = `numWin · (step .t)`. The pass is a
    `foldl` of `numWin` window steps, each with the SAME (width-independent) `.t`. -/
theorem comRVecCU_t_passMeasuredUnarySplitPC
    (dim wEmax wMmax wk bits q_start w1 w2 yBase eBase eOff numWin : Nat) (Tfam : Nat → Nat → Nat) :
    (comRVecComponentwiseUpper (passMeasuredUnarySplitPC dim wEmax wMmax wk bits q_start w1 w2
      yBase eBase eOff numWin Tfam)).t
      = numWin * (7 * (2 ^ (w1 + w2) - 1) + 14 * bits + 7 * perLookupPCFixupToffoli w1 w2) := by
  unfold passMeasuredUnarySplitPC
  apply comRVecCU_t_useq_foldl_const
  intro j
  exact comRVecCU_t_expWindowStepOfAtMulMeasuredUnarySplitPC dim wEmax wMmax wk
    (mulWidths bits wMmax j) bits q_start w1 w2 yBase eBase eOff
    (prefixW (mulWidths bits wMmax) j) (Tfam j)

/-- **The PC in-place window's `.componentwiseUpper .t`** = `2 · (mulNumWin · step .t)` — two
    PC passes (`w1 = wEmax`, `w2 = wMmax`) plus the `accYSwap` `embedU` (`.t = 0`). -/
theorem comRVecCU_t_ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC
    (dim wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat) :
    (comRVecComponentwiseUpper (ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC dim wEmax wMmax bits
      g_k g_kinv N w k)).t
      = 2 * (mulNumWin bits wMmax * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits
          + 7 * perLookupPCFixupToffoli wEmax wMmax)) := by
  unfold ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC
  have hswap : (comRVecComponentwiseUpper
      (Com.embedU (Gate.toUCom dim (accYSwap cuccaroAdder (wEmax + wMmax) bits)))).t = 0 := by
    rw [comRVecComponentwiseUpper_embedU]
    show tGateCount (Gate.toUCom dim (accYSwap cuccaroAdder (wEmax + wMmax) bits)) = 0
    rw [tGateCount_toUCom]
    exact FormalRV.Shor.WindowedCircuit.tcount_accYSwap cuccaroAdder (wEmax + wMmax) bits
  simp only [comRVecComponentwiseUpper_useq, RVec.add_t, hswap,
      comRVecCU_t_passMeasuredUnarySplitPC]
  ring

/-- **The PC rung-FOLD's `.componentwiseUpper .t`** = `t · (in-place .t)`. `foldInPlace…` is a
    `foldl` of `t` in-place windows, each with the SAME `.t` (width-independent per rung). -/
theorem comRVecCU_t_foldInPlaceMeasuredUnarySplitPC
    (dim wEmax wMmax bits N t : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) :
    (comRVecComponentwiseUpper (foldInPlaceMeasuredUnarySplitPC dim wEmax wMmax bits N t
      w gSchedule ginvSchedule)).t
      = t * (2 * (mulNumWin bits wMmax * (7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits
          + 7 * perLookupPCFixupToffoli wEmax wMmax))) := by
  unfold foldInPlaceMeasuredUnarySplitPC
  apply comRVecCU_t_useq_foldl_const
  intro k
  exact comRVecCU_t_ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC dim wEmax wMmax bits
    (gSchedule k) (ginvSchedule k) N w k

/-- **★ THE HEADLINE — the LITERAL PC two-base density oracle's `.componentwiseUpper .t`**, via
    the CANONICAL `comRVecComponentwiseUpper` counter (NO bespoke counter, NO EGate skeleton):

      `.t = (nY + nX) · 2 · mulNumWin · ((2^(wE+wM) − 1)·7 + 14·bits + 7·perLookupPCFixupToffoli)`
          = `7 · ((nY+nX)·2·mulNumWin · ((2^(wE+wM)−1) + 2·bits + (4(2^wE−1)+2(2^wM−1))))`.

    So the Toffoli count = `.t / 7` = `(nY+nX)·2·mulNumWin·((2^(wE+wM)−1) + 2·bits +
    perLookupPCFixupToffoli wE wM)` — the paper √-fixup per-lookup structure, folded over the
    `(nY+nX)·2·mulNumWin` lookups, on the LITERAL PC density oracle. -/
theorem comRVecCU_t_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
    (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    (comRVecComponentwiseUpper (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC dim
      wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)).t
      = 7 * ((nY + nX) * 2 * mulNumWin bits wMmax
          * ((2 ^ (wEmax + wMmax) - 1) + 2 * bits + perLookupPCFixupToffoli wEmax wMmax)) := by
  unfold ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
  rw [comRVecCU_t_foldInPlaceMeasuredUnarySplitPC]
  unfold perLookupPCFixupToffoli
  ring

/-- **The Toffoli count of the LITERAL PC two-base density oracle** = `.t / 7`, in the paper's
    √-fixup per-lookup structure: `(nY+nX)·2·mulNumWin·((2^(wE+wM)−1) + 2·bits +
    perLookupPCFixupToffoli wE wM)`.  Directly from the canonical `.t` (`= 7·Toffoli`). -/
theorem comRVecCU_toffoli_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
    (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    (comRVecComponentwiseUpper (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC dim
      wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)).t / 7
      = (nY + nX) * 2 * mulNumWin bits wMmax
          * ((2 ^ (wEmax + wMmax) - 1) + 2 * bits + perLookupPCFixupToffoli wEmax wMmax) := by
  rw [comRVecCU_t_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC]
  omega

/-- The LITERAL PC two-base density oracle that the PC pipeline
    `measuredUnaryPipelineSplitPC` runs (the exact instance embedded at
    `measuredUnaryPipelineSplitPC`'s middle `useq` node). -/
def pipelinePCOracle (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat) :
    FormalRV.Framework.BaseCom
      (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest)) :=
  ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
    (expTopIdxVMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest))
    wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv

/-! ## §9. PART 3 — THE UNIFICATION.  ONE theorem, ONE object: the PC pipeline FACTORS N
    (the Gap A FULL end-to-end, EHNoWrap only) AND the LITERAL PC density oracle it runs costs
    the canonical `comRVecComponentwiseUpper` √-count (paper √-fixup structure). -/

/-- **★★★ THE UNIFIED THEOREM ★★★** — on the SAME PC pipeline objects at the SAME schedule
    params:

    (i) the PC measured pipeline's success prob `P = P_meas_PC` obeys the FULL Gidney–Ekerå
        end-to-end (separating-mass ≥ `(1/2)(1/8)^s − s·dev`, positive mass, expected-shots law,
        exact multi-run recovery `ehMultiRecover = d`, RSA factor split), resting on `EHNoWrap`
        + mechanical side-conditions ONLY; AND

    (ii) the LITERAL PC two-base density oracle `pipelinePCOracle` that the pipeline runs has
         canonical `comRVecComponentwiseUpper .t` = `7 · Toffoli`, with the paper √-fixup
         per-lookup Toffoli `(nY+nX)·2·mulNumWin·((2^(wE+wM)−1) + 2·bits + perLookupPCFixupToffoli)`.

    The count is via the CANONICAL `comRVecComponentwiseUpper` on the LITERAL PC oracle — NO
    bespoke counter, NO EGate skeleton. -/
theorem ge2021_measuredUnaryPC_factors_at_paper_count
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hw1 : 2 ^ wEmax ≤ cm + rest)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := P_meas_PC S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    -- (i) the FULL Gidney–Ekerå success end-to-end (EHNoWrap + mechanical only):
    (((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1))
    -- (ii) AND the LITERAL PC density oracle costs the canonical √-count (paper structure):
    ∧ ((comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t
          = 7 * ((nY + nX) * 2 * mulNumWin (cm + rest) wMmax
              * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax))
        ∧ (comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t / 7
          = (nY + nX) * 2 * mulNumWin (cm + rest) wMmax
              * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax)) := by
  intro P dev
  refine ⟨?_, ?_, ?_⟩
  · -- (i) the FULL factoring end-to-end, transported to the PC object.
    exact ehMul_measuredUnarySplitPC_from_zero_factors_end_to_end_FULL S wEmax wMmax cm rest restDim
      wY wX nX nY w numWin ginv y_inv_inv s P_deviant params hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi
      hwC hbudget hle hfit0 hfitAll hfitT hwX hwY hnXeq hnYeq hcmpos hN hbudget2 hdim hstc hA hB ht hw
      hbits hN2 hmass hnw hs hregime hw1 hcm a b' hab hd hNfac
  · -- (ii-a) the canonical `.t` count on the LITERAL PC oracle.
    unfold pipelinePCOracle
    rw [comRVecCU_t_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC, hnYeq, hnXeq]
  · -- (ii-b) the Toffoli count = `.t / 7`.
    unfold pipelinePCOracle
    rw [comRVecCU_toffoli_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC, hnYeq, hnXeq]

/-- **Non-vacuity of the canonical PC-oracle count** (a genuine, non-trivial numeral).  At a
    concrete window schedule (`wEmax = 3`, `wMmax = 2`, `bits = 8`, `mulNumWin = 4`, one rung
    `nY+nX = 1`) the paper √-fixup per-lookup Toffoli evaluates to
    `1·2·4·((2^5−1) + 2·8 + (4·(2^3−1)+2·(2^2−1))) = 8·(31 + 16 + 34) = 8·81 = 648`, a
    non-degenerate Toffoli count carrying the split √-fixup `perLookupPCFixupToffoli`. -/
theorem pipelinePCOracle_count_witness :
    (1 + 0) * 2 * (4 : Nat) * ((2 ^ (3 + 2) - 1) + 2 * 8 + perLookupPCFixupToffoli 3 2) = 648 := by
  unfold perLookupPCFixupToffoli
  norm_num

end -- noncomputable section

/-! ## §·. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.measuredLookupAddUnarySplitPC_channel_twinConj
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.expWindowStepOfAtMulMeasuredUnarySplitPC_channel_workspaceCleanW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.passMeasuredUnarySplitPC_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.reducedPassMeasuredUnarySplitPC_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.foldInPlaceMeasuredUnarySplitPC_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC_channel_eq_flat
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.measuredUnarySplitPCOracle_stage_push
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.measuredUnarySplitPC_pipeline_channel_reduction
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.measuredUnaryPipelineSplitPC_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.P_meas_PC_eq_P_meas
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.ehMul_measuredUnarySplitPC_from_zero_factors_end_to_end_FULL
-- PART 2 — CANONICAL `comRVecComponentwiseUpper` √-count on the LITERAL PC oracle:
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_t_measuredLookupAddUnarySplitPC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_t_expWindowStepOfAtMulMeasuredUnarySplitPC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_t_passMeasuredUnarySplitPC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_t_ehWindowInPlaceReducedAtMulMeasuredUnarySplitPC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_t_foldInPlaceMeasuredUnarySplitPC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_t_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_toffoli_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.pipelinePCOracle_count_witness
-- PART 3 — the unified theorem (factoring + canonical count on the SAME PC object):
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.ge2021_measuredUnaryPC_factors_at_paper_count

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC
