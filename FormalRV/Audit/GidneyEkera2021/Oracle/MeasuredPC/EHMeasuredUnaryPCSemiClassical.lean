/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSemiClassical
  ════════════════════════════════════════════════════════════════════════════
  PAPER-FAITHFULNESS FOR THE COUNT-CARRYING (√-UNLOOKUP PC) OBJECT.

  The Gap A object already carries the paper SEMI-CLASSICAL (measure-and-feed-forward,
  Griffiths–Niu; main.tex ~L533) QFT via
  `EHMeasuredUnarySemiClassical.ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL`.
  This file gives the SAME paper-faithful semi-classical QFT to the HEADLINE PC object — the
  one that carries BOTH the PAPER √-unlookup (select-swap, zero-ancilla) oracle AND the
  canonical `comRVecComponentwiseUpper` Toffoli count.  So ONE object now carries:

      paper √-unlookup oracle  +  paper semi-classical QFT  +  canonical √-count.

  ── THE KEY OBSERVATION (why this is FREE) ────────────────────────────────────
  The PC pipeline channel `measuredUnaryPipelineSplitPC_channel` reduces to
  `pureDensity (colReindex (…).symm (phiTwin …))` with the EXACT SAME `phiTwin` as the Gap A
  object (only the ORACLE stage differs — the PC √-unlookup vs. the flat one — but the
  Bennett twin `…BennettRev`, the init gate, and `U_post = liftedTwoRegQFT` are byte-identical,
  and the two oracle stages have EQUAL channels, so the two pipelines share `phiTwin`).

  Consequently the PC object's pre-QFT state IS the template's `phiPreQFT`, and its per-control
  marginal `P_meas_PC` EQUALS the coherent measured object's `P_meas` (this is the already-proven
  `EHMeasuredUnaryPC.P_meas_PC_eq_P_meas`).  The template ALSO proves the SEMI-CLASSICAL
  marginal `P_meas_SC = P_meas` (`EHMeasuredUnarySemiClassical.P_meas_SC_eq_P_meas`), routed
  ENTIRELY through the PROVEN literal `scTwoRegIQFT` Born marginal
  `scTwoRegIQFT_partialMeasDensity_eq` (NO fiat, NO re-derivation of the SC≡coherent equivalence).

  So the SEMI-CLASSICAL PC object's marginal is `P_meas_PC_SC := P_meas_SC`, and

      P_meas_PC_SC = P_meas_SC = P_meas = P_meas_PC          (D2, the marginal weld),

  each `=` a PROVEN theorem.  The paper-faithful QFT swap adds NO assumption (the SC≡coherent
  Born marginal is proven UNCONDITIONALLY) and the count rides the ORACLE, not the QFT, so the
  canonical √-count is UNCHANGED.

  ── DELIVERABLES ──────────────────────────────────────────────────────────────
  D1  the PC pre-QFT vector `phiPreQFT` (REUSED verbatim from the template — the PC channel
      exposes the SAME `phiTwin` factorization `phiTwin = uc_eval (map_qubits id liftedTwoRegQFT)
      · phiPreQFT`, `phiTwin_factor`).
  D2  `P_meas_PC_SC` (the literal semi-classical `scTwoRegIQFT` control marginal on the pre-QFT
      state) and the MARGINAL WELD `P_meas_PC_SC_eq_P_meas_PC`, via
      `P_meas_SC_eq_P_meas` (template, REUSES `scTwoRegIQFT_partialMeasDensity_eq`) ∘
      `P_meas_PC_eq_P_meas` (PC).  NO fiat.
  D3  `ge2021_measuredUnaryPCSC_factors_at_paper_count` — the UNIFIED theorem on the SC-PC
      object: (i) the FULL factoring end-to-end with `P := P_meas_PC_SC`, AND (ii) the canonical
      `comRVecComponentwiseUpper` √-Toffoli count VERBATIM (the count rides the PC oracle).

  RESTS ON: `EHNoWrap` (sole analytic gap) + the SAME mechanical/regime/RSA/count side-conditions
  as `ge2021_measuredUnaryPC_factors_at_paper_count` + `2^wEmax ≤ cm+rest` (paper `√(2^g) ≤ n`,
  already carried by the PC object).  `hassoc` is `Nat.add_assoc` (unconditional).  NO new
  assumption from the QFT swap.  NO `sorry`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.MeasuredPC.EHMeasuredUnaryPC
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnarySemiClassical
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSemiClassical

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Resource (comRVecComponentwiseUpper)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical
  (regA regB phiPreQFT phiTwin_factor P_meas_SC P_meas_SC_eq_P_meas)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC
  (P_meas_PC P_meas_PC_eq_P_meas pipelinePCOracle perLookupPCFixupToffoli
   ge2021_measuredUnaryPC_factors_at_paper_count)
open Matrix

noncomputable section

/-! ### §1 — D1: the PC pre-QFT vector + the SAME `phiTwin` factorization.

The PC pipeline channel `measuredUnaryPipelineSplitPC_channel` reduces to
`pureDensity (colReindex … (phiTwin …))` with the SAME `phiTwin` as the Gap A object.  So the PC
object's pre-QFT state is EXACTLY the template's `phiPreQFT`, and the coherent-QFT factorization
`phiTwin = uc_eval (map_qubits id liftedTwoRegQFT) · phiPreQFT` (`phiTwin_factor`) holds VERBATIM. -/

/-- **D1 — the PC pre-QFT vector.**  The pre-QFT state (bitReverse ; colReindex ; cosetBandSwap ;
    PC-√-unlookup oracle-image via the SAME Bennett twin ; init on `basis0`) IS the template's
    `phiPreQFT` — because the PC pipeline channel exposes the SAME `phiTwin` (only the oracle
    stage differs, but its channel is EQUAL to the flat oracle's, so the resulting `phiTwin` is
    byte-identical, factoring through the SAME pre-QFT vector). -/
abbrev phiPreQFT_PC (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    Matrix (Fin (2 ^ (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
        + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))) (Fin 1) ℂ :=
  phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params

/-- **D1 (factor).**  `phiTwin = uc_eval (map_qubits id (liftedTwoRegQFT A' B' t')) · phiPreQFT_PC`
    — the PC object's `phiTwin` (byte-identical to the Gap A `phiTwin`, since the PC channel
    exposes the SAME `phiTwin`) factors through `phiPreQFT_PC` with the COHERENT QFT last factor.
    `rfl`-close via the template's `phiTwin_factor` (`phiPreQFT_PC` unfolds to `phiPreQFT`). -/
theorem phiTwin_PC_factor (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.phiTwin
        S wEmax wMmax cm rest ginv y_inv_inv params
      = uc_eval (FormalRV.SQIRPort.map_qubits (fun q => q)
            (liftedTwoRegQFT
              (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
              (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          : FormalRV.Framework.BaseUCom
              (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                  + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))
        * phiPreQFT_PC S wEmax wMmax cm rest ginv y_inv_inv params :=
  phiTwin_factor S wEmax wMmax cm rest ginv y_inv_inv params

/-! ### §2 — D2: the SEMI-CLASSICAL PC marginal and the MARGINAL WELD.

`P_meas_PC_SC` is DEFINED as the template's `P_meas_SC` (the LITERAL `scTwoRegIQFT` control Born
marginal on the pre-QFT state — the paper measure-and-feed-forward QFT).  The weld is the chain

    P_meas_PC_SC = P_meas_SC  (defn) = P_meas  (template) = P_meas_PC  (PC, reversed),

each `=` a PROVEN theorem.  The template's `P_meas_SC_eq_P_meas` routes ENTIRELY through the
PROVEN literal `scTwoRegIQFT_partialMeasDensity_eq` — NO fiat, NO re-derivation.  The PC weld
`P_meas_PC_eq_P_meas` routes through the SAME-`phiTwin` PC channel. -/

/-- **★★ D2 — the SEMI-CLASSICAL PC object's OWN density Born marginal** (`P_meas_PC_SC`).  For
    each register outcome `x`, the LITERAL paper `scTwoRegIQFT`'s control marginal on the PC
    pre-QFT state.  DEFINED as the template's `P_meas_SC` (the pre-QFT state is the SAME
    `phiPreQFT`, since the PC channel exposes the SAME `phiTwin`).  This is the paper-faithful
    (measure-and-feed-forward) analogue of `P_meas_PC`. -/
noncomputable def P_meas_PC_SC (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ) :
    Fin (2 ^ (S.ℓ + S.m)) → ℝ :=
  P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB

/-- **★★★ D2 — THE MARGINAL WELD.**  The SEMI-CLASSICAL PC object's OWN density Born marginal
    `P_meas_PC_SC` (`scTwoRegIQFT` on the PC pre-QFT state) EQUALS the coherent measured PC
    object's `P_meas_PC`, per control outcome.  Chain:

      P_meas_PC_SC = P_meas_SC  (defn)
                   = P_meas      (template `P_meas_SC_eq_P_meas`, REUSES the PROVEN literal
                                  `scTwoRegIQFT_partialMeasDensity_eq` — NO fiat)
                   = P_meas_PC   (PC `P_meas_PC_eq_P_meas`, reversed — SAME-`phiTwin` channel).

    The paper-faithful QFT swap adds NO assumption and changes NO control-register statistic.
    The extra hypothesis `2^wEmax ≤ cm+rest` (paper `√(2^g) ≤ n`) is already carried by the PC
    object. -/
theorem P_meas_PC_SC_eq_P_meas_PC
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    (hw1 : 2 ^ wEmax ≤ cm + rest)
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ) :
    P_meas_PC_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB
      = P_meas_PC S wEmax wMmax cm rest ginv y_inv_inv params
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB := by
  -- P_meas_PC_SC = P_meas_SC  (defn) = P_meas  (template) = P_meas_PC  (PC, reversed).
  unfold P_meas_PC_SC
  rw [P_meas_SC_eq_P_meas S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB]
  exact (P_meas_PC_eq_P_meas S wEmax wMmax cm rest
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) ginv y_inv_inv params
      rfl rfl rfl rfl hw1 hA hB).symm

/-! ### §3 — D3: THE UNIFIED THEOREM ON THE SEMI-CLASSICAL PC OBJECT. -/

/-- **★★★ D3 — THE UNIFIED SEMI-CLASSICAL PC THEOREM.**  ONE object carrying the PAPER
    √-unlookup oracle + the PAPER semi-classical (measure-and-feed-forward `scTwoRegIQFT`) QFT +
    the canonical `comRVecComponentwiseUpper` √-count:

    (i)  the FULL Gidney–Ekerå factoring end-to-end with the per-run probability the
         PAPER-FAITHFUL SEMI-CLASSICAL object's OWN Born marginal `P := P_meas_PC_SC` (the paper
         `scTwoRegIQFT` control marginal on the PC pre-QFT state) — separating-mass
         ≥ `(1/2)(1/8)^s − s·dev`, positive mass, expected-shots law, exact multi-run recovery
         `ehMultiRecover = d`, RSA factor split; AND

    (ii) the LITERAL PC √-unlookup density oracle `pipelinePCOracle` costs the canonical
         `comRVecComponentwiseUpper .t = 7·Toffoli`, with the PAPER √-fixup per-lookup Toffoli
         `(nY+nX)·2·mulNumWin·((2^(wE+wM)−1) + 2·(cm+rest) + perLookupPCFixupToffoli)` — UNCHANGED
         (the count rides the ORACLE, not the QFT).

    Proven by REWRITING `P_meas_PC_SC → P_meas_PC` (D2 `P_meas_PC_SC_eq_P_meas_PC`, which chains
    the PROVEN template SC weld [reusing the literal `scTwoRegIQFT_partialMeasDensity_eq`, NO
    fiat] with the SAME-`phiTwin` PC weld) into conjunct (i) of
    `ge2021_measuredUnaryPC_factors_at_paper_count`, and carrying conjunct (ii) VERBATIM.
    `hassoc` is `Nat.add_assoc` (unconditional).  RESTS ON `EHNoWrap` + the SAME
    mechanical/regime/RSA/count side-conditions — the QFT swap adds NOTHING. -/
theorem ge2021_measuredUnaryPCSC_factors_at_paper_count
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
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1))
    (hAw : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hBw : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))) :
    let P := P_meas_PC_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hAw hBw
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    -- (i) the FULL Gidney–Ekerå success end-to-end (EHNoWrap + mechanical only), SEMI-CLASSICAL P:
    (((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1))
    -- (ii) AND the LITERAL PC √-unlookup density oracle costs the canonical √-count (UNCHANGED):
    ∧ ((comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t
          = 7 * ((nY + nX) * 2 * mulNumWin (cm + rest) wMmax
              * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax))
        ∧ (comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t / 7
          = (nY + nX) * 2 * mulNumWin (cm + rest) wMmax
              * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax)) := by
  intro P dev
  -- the PC UNIFIED theorem, with the COHERENT PC marginal `P_meas_PC`.
  have hPC := ge2021_measuredUnaryPC_factors_at_paper_count S wEmax wMmax cm rest restDim
    wY wX nX nY w numWin ginv y_inv_inv s P_deviant params hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi
    hwC hbudget hle hfit0 hfitAll hfitT hwX hwY hnXeq hnYeq hcmpos hN hbudget2 hdim hstc hA hB ht hw
    hbits hN2 hmass hnw hs hregime hw1 hcm a b' hab hd hNfac
  -- weld `P = P_meas_PC_SC = P_meas_PC` (D2: template SC weld ∘ PC weld, SAME-phiTwin, NO fiat).
  have hPeq : P = P_meas_PC S wEmax wMmax cm rest ginv y_inv_inv params
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hAw hBw :=
    P_meas_PC_SC_eq_P_meas_PC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hw1 hAw hBw
  -- conjunct (ii) rides the PC ORACLE (not the QFT) — VERBATIM from `hPC`.
  refine ⟨?_, hPC.2⟩
  -- conjunct (i): rewrite `P → P_meas_PC` and invoke the PC factoring.  The `P_meas_PC` in `hPC.1`
  -- is stated with the PC theorem's own `hA/hB` (via `wX/wY/nX/nY`); after `subst`ing those to the
  -- `widthsOf`/`numWindows` forms they coincide with `hAw/hBw` up to proof irrelevance.
  subst hwX hwY hnXeq hnYeq
  rw [show P = _ from hPeq]
  exact hPC.1

end -- noncomputable section

/-! ### §4 — Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSemiClassical.phiTwin_PC_factor
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSemiClassical.P_meas_PC_SC_eq_P_meas_PC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSemiClassical.ge2021_measuredUnaryPCSC_factors_at_paper_count

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSemiClassical
