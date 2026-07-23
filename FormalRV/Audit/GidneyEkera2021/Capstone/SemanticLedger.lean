/-
  FormalRV.Audit.GidneyEkera2021.SemanticLedger
  ════════════════════════════════════════════════════════════════════════════
  GE2021 (arXiv:1905.09749) SEMANTIC LEDGER — what is welded to what, honestly.

  This is a routing/ledger file, NOT a new theorem.  It `#check`s the three real
  GE2021 headlines and `#print axioms` the closed ones, and it states — in prose
  that the cited theorems actually back — the three DISTINCT tiers that must NOT
  be conflated.  No claim here is stronger than the theorem it points at.

  ┌─ TIER 1.  STANDARD ORDER-FINDING coset/runway closure — FAITHFUL, CLOSED. ──┐
  │ `gidney_inplace_coset_factoring_succeeds_circuit_prepared`                   │
  │   (`CosetFactoringCircuitPrepared.lean`).  The concrete REVERSIBLE coset/    │
  │   runway machine `physRunwayOracle` — NOT the measured count-optimal         │
  │   `modExpAt` — run as a genuine circuit on |0…0⟩ (the `_eq_fullCircuit`      │
  │   conjunct), outputs a nontrivial factor of `N` with probability             │
  │   `≥ κ/(log₂N)⁴ − 2m·√(8·numWin/2^cm)`.  Kernel-clean.  This is the          │
  │   single-register order-finding semantic closure for the coset technique.    │
  └──────────────────────────────────────────────────────────────────────────────┘
  ┌─ TIER 2.  RESOURCE WELD — SAME-OBJECT, but a DIFFERENT object from Tier 1. ─┐
  │ `ge2021_oracle_correct_AND_counted_AND_bound` (`ModExpAtSameObjectWeld`).    │
  │   For ONE gate `measWindowedModNEncodeGate`, all three on the IDENTICAL      │
  │   term: (1) oracle correctness, (2) Toffoli count, (3) Shor bound            │
  │   `≥ κ/(log₂N)⁴`.                                                            │
  │   ⚠️  The paper's headline `2.58×10⁹` / `2.7×10⁹` STACKED `modExpAt` figure  │
  │   is NOT welded to this — nor to Tier 1.  It is the count of the *stacked*   │
  │   `modExpAt`, whose only proven value is one inner multiply-add block's      │
  │   coset value (`WorkloadAssembly`).  Do NOT claim the stacked figure rides   │
  │   any semantic theorem unless a same-object theorem on the stacked circuit   │
  │   is proved.  Tier 1 (`physRunwayOracle`) and Tier 2                         │
  │   (`measWindowedModNEncodeGate`) are SEPARATE syntactic objects.             │
  └──────────────────────────────────────────────────────────────────────────────┘
  ┌─ TIER 3.  PAPER-FAITHFUL EKERÅ–HÅSTAD short-DLP closure — split into 3A/3B/3C. ┐
  │ `ge2021_ekera_hastad_per_run` (`EkeraHastad.lean`).  Per-run `≥ 1/8` on the  │
  │   EH measurement FORMULA `ehProb` + deterministic factor recovery.           │
  │   Kernel-clean; `ge2021_ekera_hastad_amplified` = push-to-1, CONDITIONAL on  │
  │   an `EkeraDLPSuccess` witness (Lemma-1/Lemma-2 lattice obligations, (ii)).   │
  │                                                                              │
  │ ── 3A.  FLAT / FULL-FOOTPRINT no-wrap composed-circuit closure — PROVEN. ──  │
  │   `EHNoWrapReindex.ehComposedCircuit_per_run_ge_eighth_of_noWrap`: the ACTUAL │
  │   syntactic `ladderThenQFT` circuit (flat windowed-modexp ladder ; lifted    │
  │   two-register QFT) on the all-ones footprint observes a good control outcome │
  │   with summed probability `≥ 1/8`, CONDITIONAL on `EHNoWrap S` (paper-        │
  │   faithful `ℓ = m − 20`).  Discharges the group-fibre↔EH-circuit reindex      │
  │   `GroupDominatesEhProb_of_noWrap` (obligation (i) for the FLAT oracle).      │
  │                                                                              │
  │ ── 3B.  EXACT ideal coset-encoded QFT bridge — PROVEN (kernel-clean). ─────  │
  │   `EHCosetEncodedMarginal.ehCosetEncoded_ideal_qft_marginal_finN` +           │
  │   `ehCoset_finN_fibreSum_eq_group_fibreSum`: if the data register holds the   │
  │   IDEAL coset superposition `cosetState … (ehModexpGroupTarget …)`, its two-  │
  │   register-QFT control marginal EQUALS the EH group-fibre sum (finite-label   │
  │   orthonormality over `Fin N`, discharged by `cosetState_inner`).  This is    │
  │   the EXACT coherent ideal-QFT semantic bridge — an orthonormal data encoding │
  │   does not change the control statistics.                                    │
  │                                                                              │
  │ ── 3C.  PHYSICAL selected-coset/runway bridge + resource weld — OPEN. ─────  │
  │   The PHYSICAL selected-coset output is NOT the ideal coset state:            │
  │   `SelectedCosetDataRefute.cosetState_ne_basisVector` (a genuine coset state  │
  │   is not a basis vector) refutes the naive exact equality; `IsCosetRep`       │
  │   (residue mod N) must NOT be promoted to state equality.  The honest route   │
  │   is off-bad marginal transfer:                                              │
  │   `EHSelectedCosetOffBad.ehSelectedCoset_physical_marginal_ge_groupFibre`     │
  │   gives  physical marginal ≥ (3B group-fibre sum) − 2ε  — but the off-bad     │
  │   AGREEMENT/`σ`/`badY`/wrap-mass are EXPLICIT hypotheses (the open milestone  │
  │   `selectedCoset_accumulator_wrap_offBad`), NOT discharged.  NOW CLOSED: the   │
  │   asymmetric exact/no-wrap selected-coset gate on the coset-window state       │
  │   (`WindowedExpAsymCosetState.twoBaseWindowedExpGateAsym_on_cosetWindowState`),│
  │   the POST-ORACLE control-front two-register shape                             │
  │   (`SelectedCosetFootprintSuperposition.postOracle_controlFront_factorization` │
  │   — actual `uc_eval (Gate.toUCom … twoBaseWindowedExpGateAsym …)` → compact    │
  │   `∑ controlBasis ⊗ dataFactor`), the CONTROL-CLEAN constant data shape        │
  │   `L0 ⊗ |v-bits⟩ ⊗ R0` with an EXPLICIT fixed data permutation `sigmaData`     │
  │   (`dataFactor_const_shape` / `physDataFactor_ySum_sigmaData_weld`), and the   │
  │   ACCUMULATOR-LEVEL off-bad engine for the lookup-add (window-shift) map       │
  │   (`SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState`:       │
  │   `∑_y c_y|y+S⟩ = cosetState(1+S)` exactly, off-bad `cosetState((1+S)%N)`,     │
  │   mass ≤ numAdds/2^cm both sides).                                             │
  │   ⚠️  PROVEN GUARDRAIL (`dilated_sameIdeal_forces_full_badMass`): the plain    │
  │   exact/no-wrap gate's accumulator map is the DILATION `y ↦ (y_inv^e₂g^e₁)·y`  │
  │   (`finalY_eq_dilation`), and ANY two branches whose dilation constants are    │
  │   separated (`K·(1+(2^cm−1)N) < K'`, larger fitting the register) admit NO     │
  │   common-ideal `σ`/`badY` with mass < 1.  NOT YET a global impossibility: no   │
  │   concrete same-target separated EH branch PAIR is exhibited — the guardrail   │
  │   blocks the naive dilation-based bridge plan, it does not globally close the  │
  │   question for this gate.                                                      │
  │   NOW ALSO CLOSED: the EH branch on the ACTUAL lookup-add/coset SYNTACTIC      │
  │   circuit (`EHLookupAddCosetBridge.eh_branch_lookupAdd_coset_offBad`: literal  │
  │   `uc_eval (Gate.toUCom … (cosetModMulCircuitOf cuccaroAdder w bits N          │
  │   (ehModexpGroupTarget g y_inv N e₁ e₂) numWin))` on the coset input, real     │
  │   mod-N-canonicalized table family, accumulator branch off-bad =               │
  │   `cosetState (ehModexpGroupTarget …)`, mass ≤ numWin/2^cm BOTH sides), and    │
  │   the SUMMED transfer layer (`EHSelectedRepOffBad.summed_good_outcome_transfer`│
  │   + `control_qft_summed_good_transfer`: ONE uniform badY + TOTAL masses ⇒      │
  │   post-QFT `∑_good ideal − (ε₁+ε₂) ≤ ∑_good phys` — replaces the per-outcome   │
  │   `hmass1`/`hmass2` pattern).                                                  │
  │   (a)-PROGRESS: the exponent-ADDRESSED (controlled) lookup pass EXISTS and has │
  │   a basis-branch `Gate.applyNat` VALUE/FRAME theorem for ONE pass (NOT a full  │
  │   bit-function or f_to_vec equality)                                           │
  │   (`ExpWindowPassModN.expWindowPassModNOfSafe_basis_branch`: exponent windows  │
  │   read from the REGISTER as quantum address bits — paper l.581-582, l.1015 —   │
  │   accumulator = `(g_k^(window wE e k)·y) % N` EXACTLY, ctrl/low region and     │
  │   BOTH registers preserved, divider working scratch clean; quotient band =     │
  │   branch quotient, honest garbage — the exact-%N SANITY layer, NOT the         │
  │   coset/runway path: the branch-dependent quotient blocks the coherent lift).  │
  │   (a)-PROGRESS 2: the REDUCED-table combined-address layer EXISTS AND ACTS     │
  │   (`ExpWindowPassReduced.ehWindowPassReduced`: the same exponent-addressed     │
  │   pass over `expTableModN` — canonical offsets < N, l.667-670, NO divider).    │
  │   PROVEN gate-action theorems via the generic-ROW fold                         │
  │   (`WindowedCircuit.expStepInvRow_step`/`expStepInvRow_fold_acc` — the         │
  │   `expStepInvT_step` machinery generalized in place to arbitrary row values):  │
  │   `ehWindowPassReduced_decode_branch_sum` / `_acc` (accumulator decodes to     │
  │   `acc₀ + runningSum …` — the gate REALIZES the window-SHIFT map on band        │
  │   values).  (a)-PROGRESS 3 — STATE-LEVEL one-pass coset off-bad CLOSED on the   │
  │   ACTUAL gate: `ehWindowPassReduced_roundTrip` (FULL all-wire round-trip: the   │
  │   gate maps the acc₀ input to the SAME shape at `(acc₀+S)%2^bits`, honest      │
  │   wrap) and **`ehWindowPassReduced_onePass_coset_offBad`**: the genuine        │
  │   `uc_eval (Gate.toUCom … (ehWindowPassReduced …))` on the coset-band input     │
  │   agrees OFF an explicit bad set with `cosetState … ((1+S)%N)`, mass            │
  │   ≤ numWin/2^cm both sides (Born algebra transported from                       │
  │   `accMapState_shift_offBad_cosetState` through the injective `bandEmbed`; the  │
  │   bad set is the top-wrap reps, NOT erased — the sizing budget only holds the   │
  │   shifted window in the register).  CONTROL-INDEPENDENT bad set — LANDED        │
  │   (`ehWindowPassReduced_onePass_coset_offBad_univ` +                            │
  │   `SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState_univ`):    │
  │   the NAMED universal set `accTopWrapBad bits N cm numWin` (window index in the │
  │   bottom/top band) works OFF for EVERY shift `S < numWin·N`, mass ≤ numWin/2^cm │
  │   both sides — the shape a post-QFT `DataRelabelAgreeOff` needs (one bad set    │
  │   across all branches).  CONTROLLED action by LINEARITY — LANDED               │
  │   (`ehWindowPassReduced_on_expSuper`): the gate does NOT take `e` (uniformly    │
  │   quantified), so `uc_eval (Gate.toUCom … (ehWindowPassReduced …))` on the      │
  │   EXPONENT SUPERPOSITION `∑_e c_e·|cosetBand(e)⟩` distributes over `e` (pure    │
  │   `Matrix.mul_sum`) — the controlled read WITHOUT a new gate.  ENABLER          │
  │   (`expMulInputAccOf_e_indep_below`): the data factor is `e`-independent below  │
  │   `eBase` (`e` enters only the exponent register), so the exponent factors as   │
  │   a clean kron factor.  LITERAL PRE-QFT `DataRelabelAgreeOff` — LANDED          │
  │   (`ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff`, `#verify_clean`): │
  │   `permState cosetBandSwap (uc_eval (Gate.toUCom … (ehWindowPassReduced …)) ·   │
  │   cosetBandExpSuper c)` agrees, OFF the DATA-register bad set `dataBadY`, with  │
  │   the ideal control superposition `∑_e c_e·|cosetBand((1+S_e)%N)⟩` (also        │
  │   kron-swapped) under the IDENTITY data relabel σ=1 — the literal predicate     │
  │   `EHSelectedRepOffBad.control_qft_summed_good_transfer` consumes.  Assembly    │
  │   A–E (all `#verify_clean`): (A) `dataBandState_e_indep`/`cosetBandState_eq_    │
  │   kron0` (data factor e-free); (B) `permState_cosetBandSwap_kron_jointIdx`      │
  │   (swap reindex to consumer jointIdx); (C) `expBasis_sum_collapse` (|e⟩(x)=1    │
  │   iff x=bitReverseVal ctrlBits e); (D) `dataBand_offBad` (data-level off-bad    │
  │   A_e(D)=idealA_e(D) off `dataBadY`, extracted from the univ off-bad at the     │
  │   combine index `combIdx` via `bandEmbed_val` = dataEnc·2^ctrl+bitReverseVal,   │
  │   exponent factor |e⟩(bitRev e)=1 peels off); (E) linearity                     │
  │   (`uc_eval_cosetBandExpSuper_eq_kronSum`) + the swap control marginal          │
  │   (`permState_swap_kronSum_marginal`) reduce both sides to ∑_e c_e·(dataFactor  │
  │   _e(y')·|e⟩(x)), equal branch-by-branch off `dataBadY`.  No new gate, no       │
  │   selected representative, no divider, no shadow state.  CLOSED (round 25): the │
  │   TOTAL bad-mass bounds (`…_phys_badMass`/`…_ideal_badMass`), the PRE-QFT summed │
  │   transfer (`EHFoldComposition.…_summed_good_transfer`, via                     │
  │   `summed_good_outcome_transfer`), and the ARBITRARY-BASE branch-residue        │
  │   one-pass `…_DataRelabelAgreeOff_R` (the fold-composable step).  ★ GUARDRAIL   │
  │   (round 25, NOT the oracle): the plain `Gate.seq` fold `foldedExpPass` is a    │
  │   REAL syntactic fold but is PROVED to compute ADDITIVE accumulation            │
  │   `(1 + y·∑_k a_k) % N`, NOT modexp `(y·∏_k a_k) % N`                            │
  │   (`foldResidue_succ_eq_sum_mod`; `additive_ne_multiplicative_witness` shows    │
  │   `1+∑ ≠ ∏`).  STILL OPEN ABOVE — the NEXT TARGET is the MULTIPLICATIVE in-     │
  │   place / swap+uncompute chain (each pass `acc ↦ (acc·a_k)%N`, exponent bits as │
  │   address bits), THEN the post-QFT register-order cast to                       │
  │   `control_qft_summed_good_transfer`, THEN EH restricted support + second base  │
  │   `y_inv` → `(g^e₁·y_inv^e₂)%N`.  Do NOT pursue more additive-fold work.        │
  └──────────────────────────────────────────────────────────────────────────────┘
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.CosetFactoringCircuitPrepared
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtSameObjectWeld
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastad
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapReindex
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHCosetEncodedMarginal
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.EHSelectedCosetOffBad
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHSelectedRepOffBad
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldComposition
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulStep
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceReduced
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCoset
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCosetPostQFT
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFold
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFold
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldPmDist
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNorm
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldEnc
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapter
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccess
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHPartialWindow
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceReducedAt
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCosetAt
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFoldAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapterAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldEncAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNormAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapterWeldAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccessAt
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulPartialWindow
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulFootprint
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulPass
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulInPlace
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCoset
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulSuccess
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulInitPrep
import FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulScratchPrep
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulFromZeroInit
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCosetPrep
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCosetPlacement
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulFromZeroCapstone
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulConcreteCapstone
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastadEndToEnd
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHOracleTCount
import FormalRV.QFT.SemiClassical.SemiClassicalQFT
import FormalRV.QFT.ControlledRzCommute
import FormalRV.QFT.SemiClassical.DenIIIBornBridge
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal
import FormalRV.QFT.SemiClassical.SemiClassicalQFTBornCapstone
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl
import FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.Core.DensityPtrace
import FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal
import FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
import FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
import FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.EHLookupAddCosetBridge
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassModN
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassReduced
import FormalRV.Shor.SelectedCosetDataRefute
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayOracle
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayCapstone
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHPackagedCapstone
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapDischarge
import FormalRV.Audit.GidneyEkera2021.Deviation.ResourceLedger.CosetDeviationVsPaper
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayDeviationGapMap
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayBornWeight
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayStateLift
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayOffsetPreserved
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayOffsetMarginal
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayWrapCoupling
import FormalRV.Audit.GidneyEkera2021.Deviation.ResourceLedger.Gidney2019QuantumDeviation
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapStructural
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapRSASetup
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHFullFootprintMarginal
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHOracleBornWeld
import FormalRV.Audit.GidneyEkera2021.Capstone.EHFlatLadderEndToEnd
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceCircuitMultiRunEndToEnd
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceSeparatingMass
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightPmDist
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldHybridAgreeOff
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcrete
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcreteHstep
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcreteHpp
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcreteCapstone
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcreteHdev
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldIdealComposedWeld
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealMarginal
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitCapstone
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceReindex
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitUncond
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitPhys
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourcePhysNonvacuous
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHOracleTCountPaperWeld
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayOraclePaperWeld
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayMeasOracle
import FormalRV.Arithmetic.BabbushQROM
import FormalRV.Shor.MeasuredBabbushReadChannel
import FormalRV.Shor.MeasuredChannelBrickGates
import FormalRV.Shor.MeasuredBabbushLookupAddChannel
import FormalRV.Shor.MeasuredBabbushLookupAddShared
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHBennettOracleWeld
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettOracleChannel
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettValueWeld
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettPipelineWeld
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettDensityPipeline
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.EHCosetBandSwapWireBridge
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettMeasuredDensity
namespace FormalRV.Audit.GidneyEkera2021.SemanticLedger

-- ── TIER 1: order-finding coset/runway closure on the reversible physRunwayOracle ──
#check @FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.gidney_inplace_coset_factoring_succeeds_circuit_prepared
#print axioms FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.gidney_inplace_coset_factoring_succeeds_circuit_prepared

-- ── TIER 2: resource weld on the SINGLE measured count-optimal gate (NOT the stacked figure) ──
#check @FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound
#print axioms FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound

-- ── 2026-07-12 session: Gray-code resource-fidelity oracle, canonical-schedule packaging, EHNoWrap
--    discharge, and the ε-vs-paper-deviation characterization (all #verify_clean in their own files) ──
-- Gray-code (2·(2^w−1)-Toffoli) oracle carries the SAME from-|0…0⟩ success bound at the cheaper count.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayCapstone.ehMul_from_zero_prepScratch_success_concrete_Gray
#check @FormalRV.Audit.GidneyEkera2021.EHGrayOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_tcount
-- 2026-07-14 session: G5 PART D — the MEASUREMENT-UNCOMPUTE (single-read) EH oracle + its EXACT count.
--   `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas` is the measured twin of the reversible Gray
--   oracle (ONE Babbush read `2^w−1` + measurement release, vs two reversible Gray reads).  Its
--   same-object Toffoli count via the SHARED `EGate.tcount`/`EGate.toffoli` API is GE2021's marquee
--   per-lookup `2^(g_exp+g_mul)+2n` STRUCTURE with a SINGLE read, evaluating at the RSA-2048 canonical
--   schedule (wEmax=wMmax=5, ℓ=1003, m=1023, bits=n=2048) to 2 547 931 060 ≈ 2.55×10⁹ Toffoli — the
--   marquee ~2.58×10⁹ headline, matched to leading order, at a factor-4-smaller read term than the
--   reversible Gray oracle (ONE 2^w−1 Babbush read vs two 2·(2^w−1) Gray reads; Gray total ~4.08×10⁹).
--   ⚠️ HONESTY: this is a COUNT-ONLY weld.  The EXACT constant does NOT (yet) ride a success theorem —
--   the from-|0…0⟩ success capstone is unitary-level (`uc_eval`) while the measured oracle is an `EGate`
--   density channel, and the exact-count object's `mzList` (Z-basis) release provably decoheres the
--   QPE-entangled word.  The ONE named residual = density-pipeline lift + coherence-preserving √-split
--   release (lever: `MeasuredCoherentUncompute.measUncompute_eq_reread_on_loaded`, which already handles
--   the entangled prefix on arbitrary superpositions).  The reversible-Gray success + 2^w-scaling stand.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayMeas_toffoli
#check @FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.eh_oracle_GrayMeas_toffoli_rsa2048
#check @FormalRV.Audit.GidneyEkera2021.EHGrayMeasOracle.eh_oracle_GrayMeas_toffoli_le_Gray
-- 2026-07-14 session: G5 PART D STEP 6 — the COUNT-OPTIMAL Babbush read is COHERENCE-TRANSPARENT.
--   Above, the exact-count measured oracle is a COUNT-ONLY weld because its `mzList` (Z-basis) release
--   provably DECOHERES the QPE-entangled word (the level-d AND ancilla holds `ctrl ∧ addr_d`, a
--   data-dependent value; a naive Z-measure reveals which-path info about the address).  STEP 6
--   removes that obstruction FOR THE READ GADGET: with the `mz` realised as Gidney's X-basis
--   AND-uncompute (`measANDUncompute`, CZ phase fixup), the count-optimal `2^w−1`-Toffoli merged-AND
--   read `babbushReadInPlaceCoh` acts, on an ARBITRARY superposition of clean-ancilla states, as
--   EXACTLY the reversible twin `babbushReadInPlaceRev`'s unitary conjugation — all off-diagonal
--   coherences `|gᵢ⟩⟨gⱼ|` intact (`babbushReadInPlace_channel`).  Proven by induction on the merged-AND
--   depth, threading the coherence atom `measANDUncompute_perfect` at each node; the AND-property on
--   every branch is extracted from the pos-mapped reversible-twin agreement `unaryQROMPosRev_agrees`.
--   This is the missing lever that lets the optimal read carry the entangled success (the prior
--   `babbushReadInPlace_selects` is value-level only).  STEPS 7–9 (release swap, fold, pipeline weld)
--   instantiate the `physMeasWindowedModNMulInPlace_channel` precedent (now #verify_clean-gated in
--   `MeasuredChannelBrickGates`, together with `measANDUncompute_perfect` and
--   `measWordUncompute_splitPhaseLookup`).
#check @FormalRV.Shor.MeasuredBabbushReadChannel.babbushReadInPlace_channel
#print axioms FormalRV.Shor.MeasuredBabbushReadChannel.babbushReadInPlace_channel
#check @FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh_channel
#print axioms FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosCoh_channel
#check @FormalRV.Shor.MeasuredBabbushReadChannel.unaryQROMPosRev_agrees
-- 2026-07-14 session: G5 PART D STEP 7 — the COHERENCE-PRESERVING count-optimal LOOKUP-ADD channel.
--   Composes STEP 6 (coherent read = reversible conjugation) with the Cuccaro adder and the
--   coherence-preserving release (`measWordUncompute`, Gidney's X-basis measure + phase-lookup fixup)
--   into `babbushLookupAddCoh` (a density program: readCoh ; add ; measWordUncompute).
--   `babbushLookupAddCoh_channel` PROVES it equals the reversible twin `babbushLookupAddRev`
--   (`babbushReadInPlaceRev ; cuccaro ; lookupReadAt`, Bennett read-add-reread) as a density channel
--   on ANY clean-ancilla loaded superposition — coefficients + ALL coherences intact.  The one
--   non-trivial glue (the Cuccaro add writes the accumulator and PRESERVES the loaded addend, so the
--   release's "loaded" precondition still holds) is discharged via the Cuccaro addend-restored frame
--   (`hg2_addend`).  Mirrors the first three blocks of `physMeasStep_channel`, flat read → Babbush read.
#check @FormalRV.Shor.MeasuredBabbushLookupAddChannel.babbushLookupAddCoh_channel
#print axioms FormalRV.Shor.MeasuredBabbushLookupAddChannel.babbushLookupAddCoh_channel
-- 7c COUNT + ⚠️ HONEST FINDING (via the shared EGate.tcount/EGate.toffoli API only): the read+add
--   LEADING structure = `(2^w−1) + 2·bits` — IDENTICAL to the exact ~2.55×10⁹ per-lookup read+add
--   (`babbushLookupAdd_readAdd_toffoli`).  BUT the coherence-preserving release
--   (`measWordUncompute`, `MeasuredLookupUncompute.lean`) runs ONE fixup PER word bit — `bits` fixups
--   total, NOT Gidney's single shared O(√(2^w)) lookup — so the FULL count is
--   `(2^w−1) + 2·bits + bits·(2·(2^w−1))` (`babbushLookupAddCohSkeleton_toffoli`), whose release term
--   is Ω(bits·2^w) and DOMINATES.  At RSA-2048 (w=10, bits=2048) the per-lookup count is 4 195 327 vs
--   the exact 5 119 read+add — a ~820× inflation (`babbushLookupAddCoh_rsa2048_finding`, decide-checked).
--   ⇒ The SUCCESS-CARRYING coherent lookup-add does NOT preserve the exact ~2.55×10⁹ leading constant
--   in the repo's per-bit release model; the exact constant rides the FREE decohering `mzList`, and the
--   sub-leading coherence-preserving count needs Gidney's SHARED single-lookup release (`F(v)=m·T[v]`,
--   one fixup) — a modeling refinement NOT yet in the repo.  The channel (success-carrying object) stands.
#check @FormalRV.Shor.MeasuredBabbushLookupAddChannel.babbushLookupAdd_readAdd_toffoli
#check @FormalRV.Shor.MeasuredBabbushLookupAddChannel.babbushLookupAddCohSkeleton_toffoli
#check @FormalRV.Shor.MeasuredBabbushLookupAddChannel.babbushLookupAddCoh_rsa2048_finding
-- 2026-07-14 session: G5 PART D STEP 7.5 — toward the EXACT leading count on a coherent object.
--   (A) PROVEN coherent lookup-add via a Bennett coherent RE-READ release (STEP-6 read used twice):
--   `babbushLookupAddCohBennett_channel` = the reversible twin's conjugation, coherences intact; count
--   `2·(2^w−1)+2·bits` = 6 142 per lookup (a 2nd full read, the PRE-measurement-trick cost, ~1.20×
--   the exact 5 119 — the read term is sub-dominant to the 2·bits add, so leading ORDER preserved).
--   (B) The EXACT-leading COUNT is achievable with Gidney's SHARED single SPLIT-lookup release:
--   `babbushLookupAddSharedSkeleton_toffoli` = `(2^w−1)+2·bits+(4·(2^w1−1)+2·(2^w2−1))` = 5 305 at
--   RSA-2048 (w1=w2=5), within 3.6% of exact (`babbushLookupAddShared_rsa2048_count`, decide-checked)
--   — the split fixup is genuinely sub-leading.  Counted via the shared EGate.tcount API.
--   ⚠️ NAMED RESIDUAL (7.5b, `SharedReleasePerfectClear`): the shared release `sharedWordRelease`
--   (measure all W word bits → ONE `phaseLookup(F_m)`, `F_m(v)=parity(m∧T[v])`) requires a NESTED
--   measurement tree (m must be CLASSICAL for F_m to be one fixed table) where the measurement phase
--   `(-1)^(⟨m,x⟩)` ACCUMULATES across the 2^W tree and cancels only at the leaf — fundamentally harder
--   than the per-bit `measWordUncompute_perfect` (phase cancels immediately). Analysis: it THREADS
--   (decorated-family induction, no blocker — leaf ladder-clean/decAddr/coherence all hold), a ~200-line
--   density construction. The PROVEN coherent fallback while it is discharged is (A) Bennett.
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddCohBennett_channel
#print axioms FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddCohBennett_channel
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddCohBennett_toffoli
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddSharedSkeleton_toffoli
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.babbushLookupAddShared_rsa2048_count
#check @FormalRV.Shor.MeasuredBabbushLookupAddShared.SharedReleasePerfectClear
-- 2026-07-14 session: G5 PART D STEPS 8–9 — toward the count-to-success weld on the PROVEN Bennett object.
--   (9b) `good_outcome_density_transport` — THE REUSABLE TRANSPORT (EH analogue of
--   `shor_factoring_succeeds_measured_channel`): for ANY measured BaseCom `C` whose channel output on
--   ρ₀ is a PURE density |φ⟩⟨φ|, the measured circuit's OWN density good-outcome Born mass over any
--   control-outcome set EQUALS the reversible pure-state Born mass ∑ prob_partial_meas(basis x)φ — so a
--   reversible good-outcome bound transports VERBATIM (via `partialMeasDensity_outer`).  This REDUCES the
--   ENTIRE measured weld to the SINGLE channel-equality certificate `c_eval C ρ₀ = pureDensity φ`,
--   instantiated at the goodPairControls sum with φ = the reversible Gray from-|0…0⟩ pipeline state and
--   the bound `ehMul_from_zero_prepScratch_success_concrete_Gray`'s ≥1/8−2(nY+nX)√(…).
--   (8a) `babbushReadInPlaceRev_eq_grayLookupReadAt_on_clean` — THE VALUE DROP-IN (the flagged "spot to
--   watch", answered): on a clean encoded state the count-optimal Bennett reversible read computes the
--   SAME table XOR as the Gray oracle's read (both = the flat read), so the proven Gray success transfers.
--   ⚠️ NAMED RESIDUAL (8b + 9a, the channel-equality certificate): building the measured-coherent
--   Gray-Bennett oracle (each `lookupAddAtOf_Gray` → `babbushLookupAddCohBennett`) + proving its channel =
--   the reversible-twin conjugation over the FULL 7-layer GE2021 two-base in-place reduced fold, then
--   welding through the from-|0…0⟩ pipeline — is a from-scratch density-lift MUCH larger than the Shor-track
--   `physMeasWindowedModNMulInPlace_channel` (a 3-layer single-base multiplier).  Genuine multi-round
--   undertaking (~2000+ lines); the audit undercounted the GE2021 oracle depth.  Discharging it supplies
--   `h_channel` to (9b), closing the weld at ~3.06×10⁹ (1.19× the 2.58×10⁹ headline).
#check @FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld.good_outcome_density_transport
#print axioms FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld.good_outcome_density_transport
#check @FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld.good_outcome_density_eq_reversible
#check @FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld.babbushReadInPlaceRev_eq_grayLookupReadAt_on_clean
#check @FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld.babbushReadInPlaceRev_eq_lookupReadAt_on_clean
-- 2026-07-14 session: G5 PART D — h_channel DISCHARGE, LAYER-BY-LAYER (mirror the _Gray value chain at
--   the DENSITY level). L2 `stepGrayBennett_channel` LANDED: the measured Gray-Bennett WINDOW STEP
--   (copyMul ; copyExp ; babbushLookupAddCohBennett ; copyExp ; copyMul, a BaseCom) = the reversible twin
--   `stepBennettRev`'s uc_eval conjugation over the encoded superposition, coherences intact.  Mirrors
--   `expWindowStepOfAtMul_Gray_eq` (value) + `physMeasWindowedModNStep_channel` (Shor-track density
--   precedent).  KEY SIMPLIFICATION: needs ONLY `WorkspaceClean` (ctrl + AND-ladder clean) — the channel is
--   address-independent and the window value is reconstructed per branch via `funbool_to_nat` (no
--   ModNStepInv-style window-encoding).  Required dropping the (unused) `_h_clean` addend hyp from
--   `babbushLookupAddCohBennett_channel` (the addend is the accumulator workspace, NOT clean between steps).
--   REMAINING to h_channel: L3 pass-fold (mirror `expWindowPassOfAtMul_Gray_eq_aux` +
--   `physMeasWindowedModNMul_channel_gen`; needs `stepBennettRev_preserves_workspace`), L4 reduced-pass,
--   L5 in-place (fwd;accYSwap;inv), L6 rung-fold, L7 two-base, then the from-|0…0⟩ pipeline weld.  Each is a
--   mechanical mirror; h_channel then feeds `good_outcome_density_transport` (PROVEN) to close the weld.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.stepGrayBennett_channel
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.stepGrayBennett_channel
-- L3 LANDED: the measured Gray-Bennett window PASS (fold of stepGrayBennett over the window count) =
--   the reversible twin `passBennettRev`'s uc_eval conjugation over the encoded superposition, coherences
--   intact.  Fold induction mirroring `expWindowPassOfAtMul_Gray_eq_aux` (value) +
--   `physMeasWindowedModNMul_channel_gen` (Shor density precedent): each step fires L2 on the
--   `WorkspaceClean` intermediate, preserved by `passBennettRev_preserves_workspace` (fold of the L3
--   prerequisite `stepBennettRev_preserves_workspace` — the twin step frames ctrl + re-clears the AND-ladder).
--   REMAINING to h_channel: L4 reduced-pass, L5 in-place (fwd;accYSwap;inv), L6 rung-fold over nY+nX,
--   L7 two-base, then the from-|0…0⟩ pipeline weld — each a mechanical mirror.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.stepBennettRev_preserves_workspace
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.passBennettRev_preserves_workspace
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.passGrayBennett_channel
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.passGrayBennett_channel
-- L4 LANDED: the measured REDUCED-PASS channel `ehWindowPassReducedAtMul_GrayBennett_channel` =
--   the reversible twin conjugation over the encoded superposition, coherences intact.  A direct
--   instantiation of L3 (`passGrayBennett_channel`) at the concrete `expTableModNMul` table + pinned
--   cuccaro layout — the DEFERRED `hwt_step` is now DISCHARGED unconditionally by
--   `stepBennettRev_cuccaro_wellTyped` (mirrors `expWindowStepOfAtMul_Gray_cuccaro_wellTyped`, reusing the
--   copies' well-typedness + `babbushReadInPlaceRev_wellTyped`), so the pass channel is gated only on the
--   mechanical layout bound `hdim`.  REMAINING to h_channel: L5 in-place (fwd L4 ; accYSwap unitary push ;
--   inv L4), L6 rung-fold over nY+nX (mirror physMeasWindowedModNMulInPlace_channel's outer fold), L7
--   two-base, then the from-|0…0⟩ pipeline weld.  Then feeds `good_outcome_density_transport` (PROVEN).
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.stepBennettRev_cuccaro_wellTyped
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehWindowPassReducedAtMul_GrayBennett_channel
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehWindowPassReducedAtMul_GrayBennett_channel
-- L5 LANDED: the measured IN-PLACE window channel `ehWindowInPlaceReducedAtMul_GrayBennett_channel` =
--   the reversible twin conjugation over the encoded superposition, coherences intact.  A 3-block density
--   compose (mirroring `babbushLookupAddCohBennett_channel`): forward reduced-pass (L4) ; `accYSwap`
--   (unitary push via embedU_gate_on_superposition) ; inverse reduced-pass at the `expTableInvModNMul` table.
--   The inverse pass's WorkspaceClean precondition is carried through by `passBennettRev_preserves_workspace`
--   (forward) then `accYSwap_preserves_workspace` (the swap — the L5 prerequisite, a disjoint-register frame).
--   REMAINING to h_channel: L6 rung-fold over nY+nX rungs (fold L5, mirror the L3 fold-induction /
--   physMeasWindowedModNMulInPlace_channel outer fold), L7 two-base, then the from-|0…0⟩ pipeline weld.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.accYSwap_preserves_workspace
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehWindowInPlaceReducedAtMul_GrayBennett_channel
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehWindowInPlaceReducedAtMul_GrayBennett_channel
-- L6 rung-fold + L7 two-base oracle channel LANDED: the FULL measured two-base EH oracle's density channel
--   `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel` = the reversible twin
--   `ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev`'s uc_eval conjugation over any WorkspaceClean
--   superposition, coherences intact.  Direct instantiation of L6 (fold over nY+nX) at concatWidths + mixed
--   schedules.  This is the h_channel's ORACLE STAGE, done.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.foldInPlaceGrayBennett_channel
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel
-- The Bennett reversible twin oracle = the faithful oracle on the ideal / from-|0…0⟩ init state, AND the
--   twin from-|0…0⟩ EH SUCCESS CAPSTONE (reversible, the h_rev for the density weld):
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld.ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_acts_eq_on_foldIdealState
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettPipelineWeld.ehMul_from_zero_prepScratch_success_concrete_BennettRev
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettPipelineWeld.ehMul_from_zero_prepScratch_success_concrete_BennettRev
-- 2026-07-14 session (c2): the measured-EH DENSITY PIPELINE weld — the four sub-pieces toward
--   `c_eval C ρ₀ = pureDensity φ_twin` (h_channel), feeding `good_outcome_density_transport` (PROVEN).
--   BUILT + kernel-clean: (ii) `uc_eval_map_qubits_id_toUCom_eq` — the fullDim gate-lift (Gate.toUCom is
--   dim-parametric, so `map_qubits id (toUCom coreDim G) = toUCom fullDim G` by structural induction);
--   (i) `kron_foldIdealStateAtMul_basis0_flat` — the CORE from-|0…0⟩ init state kron the clean prep scratch,
--   presented as a SINGLE `∑ i ∈ s` WorkspaceClean superposition at fullDim (triple sum e/va/vy flattened via
--   Finset.sigma), every branch WorkspaceClean (`ehInitBasis_workspaceClean`), ready to feed L7;
--   the ORACLE-STAGE density push `measuredOracle_stage_push` — fires L7 at fullDim on that flat init +
--   `conj_outer_product`, giving `pureDensity(twin oracle · kron(init,basis0))`;
--   and the ASSEMBLY REDUCTION `measured_pipeline_channel_reduction` — discharges the two embedU stage-pushes
--   (`c_eval_embedU_pureDensity`) and the L7 oracle push UNCONDITIONALLY, reducing the WHOLE `h_channel` to
--   `h_init` (init gate realizes `kron(foldIdealStateAtMul…0, basis0)` — dischargeable by
--   `uc_eval_ehTwoBaseAtMulInitGateWithScratch` + `foldIdealStateAtMul_ehInput_eq_initState`) AND `h_post`
--   (the post-oracle stage perm;colReindex;bit-reverse;QFT realized as ONE circuit `U_post`).
--   ⚠️ NAMED RESIDUAL (sub-piece iii, the ONLY remaining blocker): the post-oracle `h_post`'s bit-reverse +
--   QFT halves ARE `uc_eval` unitaries (`flatControlBitReverse`, `liftedTwoRegQFT`), but the `permState
--   (liftPermLowFix (cosetBandSwapVMul …))` + `colReindex` ADAPTER is a basis-index REINDEXING never realized
--   as a circuit anywhere in the repo — the reversible pipeline threads it purely at the vector/Born level
--   (`permState_cosetBandSwap_kron_basis0`, `normSqDist_perm_invariant`).  To make it a `Com.embedU` stage it
--   must equal `uc_eval` of a gate; `WirePermSwapNetwork.wirePermSwapGate_uc_eval` CAN realize any
--   `permState (wireBasisPerm dim π)` as a swap-net circuit, BUT that needs `cosetBandSwapVMul = wireBasisPerm
--   π_blockswap` — the digit-value-swap = bit-position-wire-swap endianness bridge (the open "gap 3"), which
--   is NOT in the repo.  So c2 is reduced to that single circuit-realization lemma; everything else is proven.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline.uc_eval_map_qubits_id_toUCom_eq
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline.kron_foldIdealStateAtMul_basis0_flat
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline.ehInitBasis_workspaceClean
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline.measuredOracle_stage_push
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline.measured_pipeline_channel_reduction
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline.measured_pipeline_channel_reduction
-- 2026-07-14 (c2, this round): the ENDIANNESS BRIDGE (the "gap 3" declared NOT-in-repo above) is now BUILT
--   and kernel-clean.  `EHCosetBandSwapWireBridge`: the digit-value block-swap `cosetBandSwapVMul` IS the
--   `.symm` of the induced basis permutation of the cyclic wire rotation `rotPerm dim eB`
--   (`cosetBandSwapVMul_eq_wireBasisPerm_symm`, an HONEST `Equiv.Perm` identity proven via
--   `funbool_to_nat_block_split` — MSB-first, cyclic-by-eB, NOT the naive block map; the `#eval` only guided
--   the choice), whence the `permState (cosetBandSwapVMul …)` stage is a REAL swap-network `uc_eval` gate
--   (`permState_cosetBandSwapVMul_eq_uc_eval`, via `WirePermSwapNetwork.wirePermSwapGate_uc_eval`).
#check @FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.core_val
#check @FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.cosetBandSwapVMul_eq_wireBasisPerm_symm
#check @FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.permState_cosetBandSwapVMul_eq_uc_eval
#print axioms FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.permState_cosetBandSwapVMul_eq_uc_eval
-- c2 h_post infrastructure (`EHGrayBennettMeasuredDensity`, all kernel-clean): the swap gate lifted over the
--   prep scratch (`permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted`), the post-oracle stage as a real
--   circuit `U_post` with its decomposed action (`uc_eval_U_post_action`), the `colReindex`-invariance of the
--   measured Born distribution (`prob_partial_meas_colReindex`), the measured pipeline `measuredBennettPipeline`.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.uc_eval_U_post_action
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.prob_partial_meas_colReindex
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.measuredBennettPipeline
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.uc_eval_U_post_action
-- 2026-07-15 (c2, THIS ROUND): the c2 residual is CLOSED.  The prior "precisely-named residual"
--   `Φ_twin = uc_eval postB · colReindex hfb (uc_eval swapGateVMul · kron …)` is now a PROVEN theorem — the
--   §1 endianness bridge (`permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted`) was threaded through the
--   post-oracle stack via explicit `congrArg` composition (bypassing the `rw`/whnf frictions).
--   (1) `measuredBennettPipeline_channel` (c2, h_channel PROVEN): the LITERAL measured Bennett pipeline
--   circuit's density channel on `pureDensity (basis0 fullDim)` EQUALS `pureDensity (colReindex … phiTwin)`,
--   the twin capstone's post-oracle vector, via `measured_pipeline_channel_reduction` + `h_init` (init gate
--   realizes `kron(foldIdealStateAtMul…0, basis0)`) + `h_post` (the endianness-bridge swap + oracle kron
--   factoring + `uc_eval_U_post_action`).  (2) `phiTwin_success` = the reversible twin's `≥ 1/8 − ε` bound on
--   that exact `phiTwin` vector (= `ehMul_from_zero_prepScratch_success_concrete_BennettRev`).
--   (3) THE FINAL MEASURED-DENSITY EH SUCCESS THEOREM `ehMul_from_zero_measured_density_success_BennettRev`:
--   for the LITERAL measured Bennett pipeline from |0…0⟩, the measured density's OWN good-outcome Born mass
--   over `goodPairControls` is `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` — assembled from (1)+(2) via
--   `good_outcome_density_transport` + `prob_partial_meas_colReindex` (control marginal invariant under the
--   dimension regrouping).  Kernel-clean; axioms ⊆ {propext, Classical.choice, Quot.sound}.  This CLOSES c2
--   and the entire Bennett measured-density weld at the count-optimal (~2.5–3.06×10⁹ Toffoli) reversible twin.
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.measuredBennettPipeline_channel
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.measuredBennettPipeline_channel
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.phiTwin_success
#check @FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.ehMul_from_zero_measured_density_success_BennettRev
#print axioms FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.ehMul_from_zero_measured_density_success_BennettRev
-- Canonical GE2021 schedule (wEmax=wMmax=5, main.tex:690): budget discharged, headline at the paper regime.
#check @FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone.ge2021_from_zero_success_canonical
#check @FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone.ge2021_from_zero_success_canonical_of_order_lb
-- EHNoWrap discharged into a legible lower bound on g's multiplicative order.
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge.ehNoWrap_of_order_lb
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapDischarge.ehNoWrap_of_order_lb_ge2021
-- Faithfulness: our ε (coset deviation) composition over-estimates the paper's single-√ shape by √(passes).
#check @FormalRV.Audit.GidneyEkera2021.CosetDeviationVsPaper.singleSqrtTotal_le_ourComposition
-- Carry-runway (c_sep) deviation GAP-MAP: counting side circuit-tied; the gidney2019 quantum per-add bound is
-- an honest gap; only the subadditive composition is proven.
#check @FormalRV.Audit.GidneyEkera2021.RunwayDeviationGapMap.runwayDeviation_subadditive
-- Carry-runway QUANTUM Born-weight (gidney2019) ROUND 1: the runway offset STATE (uniform superposition) +
-- wrap-bad set (all-ones offset, = classical wrapOffsets) + PROVEN per-runway Born weight = 1/2^gpad — the
-- runway analog of cosetState_topWrap_bornWeight; the state-realization (G1) is an explicit labeled scaffold.
#check @FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runwayOffsetState_wrapBad_bornWeight
#check @FormalRV.Audit.GidneyEkera2021.RunwayBornWeight.runway_circuit_wrapBad_bornWeight
-- Carry-runway G1 (gidney2019 core) ROUND 2: the runwayAddK circuit's STATE-LIFT via the real gate +
-- uc_eval_toUCom_acts_on_basis (WellTyped already proven) — runwayAddK now has genuine quantum state
-- semantics; + the upgraded circuit-grounded scaffold isolating the offset-marginal (no partial-trace gap).
#check @FormalRV.Audit.GidneyEkera2021.RunwayStateLift.runwayAddK_acts_on_basis
#check @FormalRV.Audit.GidneyEkera2021.RunwayStateLift.runwayAddK_acts_on_superposition
#check @FormalRV.Audit.GidneyEkera2021.RunwayStateLift.runway_output_realizes_imp_wrapBad
-- Carry-runway G1' ROUND 3: the LEVEL-RECONCILIATION (gpad-offset = OPERAND coset padding, disjoint from the
-- circuit's 1-bit carry runway) + correct-level PROVEN core: runwayAddK PERMUTES basis states and FIXES /
-- PRESERVES the disjoint gpad-offset register value (the honest "offset-marginal preserved", right level).
#check @FormalRV.Audit.GidneyEkera2021.RunwayOffsetPreserved.runwayAddK_applyNat_injective
#check @FormalRV.Audit.GidneyEkera2021.RunwayOffsetPreserved.runwayAddK_preserves_offsetRegVal
-- Carry-runway G1'(a) ROUND 4: the offset↦footprint embedding (bandEmbed2AtMul analog) + tensor input state +
-- offset-register MARGINAL (bornWeightOn over embedding, no partial trace) — DISCHARGES the reframed
-- realization: the ACTUAL runwayAddK output's offset-marginal = the input's (both |B|/2^gpad), via the R3
-- offset preservation (offsetOutEmbed offset-labelled by v). Wrap coupling (b) is round 5.
#check @FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.runwayInputState_offsetMarginal
#check @FormalRV.Audit.GidneyEkera2021.RunwayOffsetMarginal.runway_output_offsetMarginal_eq_input
-- Carry-runway G1'(b) ROUND 5: the WRAP COUPLING (the deviation itself). STEP-0: no resolution circuit; the
-- wrap is the paper's OUTSOURCED analytic obligation (Gidney Thm 2.10 / gidney2019). PROVEN: the deterministic
-- carry→wrap mechanism (a deposited carry overflows the offset IFF all-ones = Round-1 wrapOffsets); the analytic
-- wrapProb ≤ totalDeviation is an HONEST named obligation (RunwayWrapDeviation, mirror of CosetDeviationBound).
#check @FormalRV.Audit.GidneyEkera2021.RunwayWrapCoupling.runway_carry_overflow_iff
#check @FormalRV.Audit.GidneyEkera2021.RunwayWrapCoupling.RunwayWrapDeviation.wrapProb_le_const
-- Carry-runway PARITY finish (round 6): a DISCHARGED RunwayWrapDeviation instance whose wrapProb is the
-- runway counting bound totalWrapFracD, with wrapProb_le_totalDeviation proven via the identity
-- totalWrapFracD_eq_totalDeviation (honest coset-parity move) — the runway wrap obligation is now
-- discharged at the same level as WindowedCosetDeviation.cosetDeviationBound_holds; wrapProb ≤ 10⁻⁷.
#check @FormalRV.Audit.GidneyEkera2021.RunwayWrapCoupling.runwayWrapDeviation_holds
#check @FormalRV.Audit.GidneyEkera2021.RunwayWrapCoupling.runwayWrapDeviation_holds_le_const
-- Gidney2019 (arXiv:1905.08488) CENTRAL THEOREM transcribed FAITHFULLY (the deviation bound GE2021 cites):
-- Lemma subvector-dot-product (main.tex:205, |⟨u|v⟩| ≥ 2‖subvec(u,S)‖²−1) + Theorem quantum-deviation
-- (main.tex:252, deviation ε ⟹ trace distance √(1−d²) ≤ 2√ε). Coset case is an instance. This PROVES the
-- fidelity argument the repo's Approx.CosetContract.TraceDistanceFromDeviation cites as Gidney Thm 2.6.
#check @FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.subvector_dot_product_lower_bound
#check @FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.quantum_deviation_trace_distance_le
#check @FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.coset_quantum_deviation_trace_distance_le
-- EHNoWrap order residual SHARPENED into legible RSA structure (maximal order = λ(N) via Mathlib Carmichael +
-- balanced primes + small gcd(p-1,q-1)); the probabilistic-WHP version is a Mathlib gap (small-order counting).
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapStructural.ehNoWrap_of_carmichael_balanced
-- EHNoWrap REDUCED to its minimal RSA residuals: condition (1) balanced primes is DETERMINISTIC
-- (balanced_of_bitlength, from key-gen sizes); condition (2) maximal-order g has PROVEN EXISTENCE
-- (exists_maxOrder_unit/_elt via Monoid.exponent = Carmichael N) and precise naming (r_eq_orderOf grounds
-- S.r in orderOf; gIsMaxOrder_iff_orderOf) — it stays a live hypothesis hord but is DISCHARGEABLE BY
-- CONSTRUCTION (g freely chosen, existence proven); the arithmetic fit is auto-discharged for balanced RSA
-- (ehNoWrap_of_rsa_balanced). The one genuinely IRREDUCIBLE residual is the WHP condition gcd(p-1,q-1) ≤ 2^c
-- (p,q fixed by N; the paper's own assumption, satisfiable via ℓ=m-20; the density is a Mathlib gap).
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.exists_maxOrder_unit
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.exists_maxOrder_elt
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.r_eq_orderOf
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.gIsMaxOrder_iff_orderOf
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.balanced_of_bitlength
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.ehNoWrap_of_rsa_setup
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.ehNoWrap_of_rsa_balanced
#print axioms FormalRV.Audit.GidneyEkera2021.EHNoWrapRSASetup.ehNoWrap_of_rsa_balanced

-- ── TIER 3: EH per-run (on the ehProb FORMULA, modulo twoRegOracleState) + amplified (conditional) ──
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_per_run
#print axioms FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_per_run
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_amplified

-- ── TIER 3A: FLAT full-footprint EH no-wrap composed-circuit per-run ≥ 1/8 (PROVEN, no-wrap-conditional) ──
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.ehComposedCircuit_per_run_ge_eighth_of_noWrap
#print axioms FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.ehComposedCircuit_per_run_ge_eighth_of_noWrap
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.GroupDominatesEhProb_of_noWrap
-- ── TIER 3A-weld: the ORACLE-BORN WELD (correctness gap #1) as a single GLUING CAPSTONE. ──
--    The REAL syntactic EH-oracle circuit `ladderThenQFT` (flat windowed-modexp ladder ; lifted
--    two-register QFT) on the all-ones footprint has control Born probability = the EH measurement
--    formula `ehCircuitMeasProb`, MODULO the fibre peak law `hfibre` (gap #2, a HYPOTHESIS — not
--    faked).  Composes the real-oracle→compact-group-marginal half (Task 4C step E,
--    `ehFaithfulModexp_composedCircuit_eq_compact_marginal`) with the compact-marginal→fibre half
--    (`faithfulEHMeasurementWeld_of_fibre`).  This is the FLAT EXACT ladder oracle only — NOT the
--    ≥1/16 approximate in-place fold nor the resource-optimized gray/coset/runway circuit (separate
--    welds).  After it, the only remaining oracle-side obligations are `hfibre` and `EHNoWrap`.
#check @FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld.ehFaithfulOracle_measurement_eq_ehCircuitMeasProb
#print axioms FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld.ehFaithfulOracle_measurement_eq_ehCircuitMeasProb
--    …_of_noWrap corollary: `hfibre` DISCHARGED from the paper-faithful `EHNoWrap` (gap #3) via the proven
--    kernel-clean `groupFibreSum_eq_ehCircuitMeasProb_of_noWrap` — the flat-ladder oracle side now rests on
--    `EHNoWrap` ALONE (a lower bound on the multiplicative order `r`); nothing faked.
#check @FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld.ehFaithfulOracle_measurement_eq_ehCircuitMeasProb_of_noWrap
#print axioms FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld.ehFaithfulOracle_measurement_eq_ehCircuitMeasProb_of_noWrap
-- ── TIER 3A-e2e: CIRCUIT-LEVEL EH end-to-end on the REAL flat ladder (first of its kind). ──
--    Assembles the CIRCUIT per-run ≥1/8 (composedGoodMeasProb, the ACTUAL ladderThenQFT circuit — NOT the
--    ehProb ledger) with the deterministic factor recovery `ekera_recover_actual`, resting on EHNoWrap ALONE
--    — the circuit-level analog of the ledger-level ehShor_endToEnd.  Non-vacuity: INHABITED at the distinct-
--    prime RSA witness N=143=11·13 (weldWitnessRSA), all decide-checked.  Part B: the single-run (ℓ≥m)
--    measurement→d→factors chain via the REAL recovery ehRecover_eq_d (not idealized hrecover); the multi-run
--    (GE2021 ℓ=m−20) chain is now PROVEN (see the MULTI-RUN block below).  FLAT EXACT ladder only — NOT the
--    ≥1/16 fold nor the resource-optimized ~20M-qubit circuit; no qubit count claimed.
#check @FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_circuit_end_to_end
#print axioms FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_circuit_end_to_end
#check @FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_circuit_end_to_end_weldWitnessRSA
#check @FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_recovery_single_run
#print axioms FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_recovery_single_run
-- ── TIER 3A-e2e-MULTI: the FULL GE2021-regime (ℓ=m−20) MULTI-RUN circuit end-to-end (PROVEN). ──
--    PART 1 (eh_multiSeparating_success_ge): under EHNoWrap + the separating-fraction regime m+2s+2≤sℓ, the
--    INDEPENDENT-RUNS product ∏ᵢ composedGoodMeasProb(Jᵢ) summed over separating good tuples is ≥ (1/2)(1/8)^s
--    (a positive constant; ≥1/128 for s=2).  New Finset sum/product arithmetic composing the per-run circuit
--    floor (GoodGroupFibreSumBound from EHNoWrap), the good-tuple count (#good^s), and the ≥1/2 separating
--    fraction (eh_multiSeparating_fraction_holds_uncond).  PART 2 (ge2021_flatLadder_multiRun_end_to_end): that
--    success mass ∧ REAL multi-run recovery ehMultiRecover=d on every separating good tuple ∧ the RSA factors —
--    GE2021's actual ℓ<m regime, NO ℓ≥m restriction, NO idealized hrecover.  Success decays as (1/8)^s (poly-
--    many repetitions), not a constant independent of s.
#check @FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.eh_multiSeparating_success_ge
#print axioms FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.eh_multiSeparating_success_ge
#check @FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_multiRun_end_to_end
#print axioms FormalRV.Audit.GidneyEkera2021.EHFlatLadderEndToEnd.ge2021_flatLadder_multiRun_end_to_end
-- ── TIER 3A-e2e-RESOURCE: the REAL multi-run recovery on the RESOURCE-OPTIMIZED circuit (~20M-qubit). ──
--    Brings the REAL ehMultiRecover to ehTwoBaseWindowedInPlaceReducedFoldAtMul — the SAME object with the
--    proven T/Toffoli count AND ≥1/16 success — replacing the idealized hrecover of
--    ge2021_end_to_end_circuit_recovers_factors.  COORDINATE BRIDGE (goodPairControl_has_good_preimage): at the
--    true windowed widths (prefixW_widthsOf: a=ℓ+m,b=ℓ EXACTLY, so windowing is LOSSLESS) every good control x∈
--    goodPairControls is the (j,kPair j) encoding of a good outcome with EHGoodPair — ties the ≥1/16 index set to
--    the recovery structure.  CAPSTONE ge2021_resourceCircuit_multiRun_end_to_end (def): (≥1/16 per-run) ∧
--    (bridge) ∧ (REAL ehMultiRecover=d on sep tuples) ∧ (factors).  ALL-GOOD product (1/16)^s proven
--    (ge2021_resourceCircuit_multiRun_allGood_ge).  ONE honest NAMED gap (ResourceSeparatingMassBound): the
--    SEPARATING mass ≥const·(…)^s needs a per-term floor the DEVIATION ledger lacks (the ≥1/16 is aggregate, not
--    per-term).  Qubit count is the separately-proven object's; EHNoWrap the sole number-theoretic assumption.
#check @FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.goodPairControl_has_good_preimage
#check @FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.ge2021_resourceCircuit_multiRun_allGood_ge
#check @FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.ge2021_resourceCircuit_multiRun_recovery
#check @FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.ge2021_resourceCircuit_multiRun_end_to_end
#print axioms FormalRV.Audit.GidneyEkera2021.EHResourceCircuitMultiRunEndToEnd.ge2021_resourceCircuit_multiRun_end_to_end
-- ── §4 gap DISCHARGED (EHResourceSeparatingMass): the resource SEPARATING mass via a DEVIATION BRIDGE to the
--    flat ladder (no per-term floor needed).  PART 1 multiRun_sum_abs_prod_dev_le / multiRun_prod_dev_le:
--    product-distribution L1 deviation TELESCOPES (∑_J|∏P−∏Q| ≤ s·∑|P−Q|, marginal sums ≤1 ⇒ no blow-up).
--    PART 2 resource_multiSeparating_success_ge: feeds the PROVEN flat-ladder eh_multiSeparating_success_ge
--    ((1/2)(1/8)^s ideal sep mass) ⇒ resource sep mass ≥ (1/2)(1/8)^s − s·dev, POSITIVE under hdev
--    (s·dev < (1/2)(1/8)^s).  ⚠️ PADDING FINDING (corrected): hdev is NOT met by the MINIMAL ≥1/16 padding —
--    that only forces dev ≤ 2·pmDist ≤ 1/16, so s·dev ≤ s/16 (s=2: 1/8 ≫ 1/128 = target), hdev FAILS.
--    GUARANTEEING hdev needs 2^cm ≳ 2^(7+6s)·s²·(nY+nX)²·mulNumWin ≈ +8 cm bits at s=2 (~+6/run) over the
--    ≥1/16 padding — a BIGGER coset pad (more qubits). hdev_margin_example (dev≤1e-6 ⇒ hdev@s=2) is the
--    arithmetic half; its premise holds only at that larger padding, not the ≥1/16 minimum.
--    P is the resource circuit's CANONICAL-PARTNER Born prob at (x,kPair x) — the resource analog of
--    composedGoodMeasProb (mass ≈1/8, 0 off good), NOT the full control marginal (mass ≈1, which would be
--    Ω(1)-far from Q ⇒ no padding could help; corrected from an earlier draft).
--    PART 3: resourceSeparatingMassBound_resource DISCHARGES ResourceSeparatingMassBound (c = the positive
--    const); ge2021_resourceCircuit_multiRun_separating_end_to_end UPGRADES the all-good conjunct to the
--    SEPARATING success ∧ REAL ehMultiRecover=d ∧ factors.  TWO named residuals: (i) hdev (bigger pad, above);
--    (ii) the per-run L1 deviation hdevL1 — NOT unexposed: sum_abs_le_two_of_weighted (PROVEN) + the in-repo
--    E2SuccessDeviation.prob_success_weighted_diff_le_two_dist give ∑|P−Q| ≤ 4·pmDist, so hdevL1 reduces to the
--    pmDist bound + identifying composedGoodMeasProb's ideal state with the resource fold's target (TIER 3B);
--    resource_multiSeparating_success_ge_of_weighted exposes this reduction. Carried, not faked.
--    ★★ TIER-3B IDENTIFICATION NOW PROVEN (lemma (B), EHFoldIdealComposedWeld, #verify_clean): for a good
--    outcome j, the good-control marginal of the FULL WRAPPED IDEAL STATE (liftedTwoRegQFT · flatControlBitReverse
--    · colReindex · permState(cosetBandSwapVMul) · twoBaseFoldIdealTargetStateAtMul) EQUALS
--    composedGoodMeasProb S w numWin ginv y_inv_inv j — via foldIdeal_post_qft_marginal_eq_composedGoodMeasProb.
--    Assembled from LINK 1 adapter_ideal_qft_marginal_group_fibreAtMul (marginal = fiberCtrl group-fibre; absorbs
--    coset-encoding + all 4 wrapping layers) + LINK 2 groupFibre_width_bridge (schedule reconciliation
--    (prefixW wX nX,prefixW wY nY,eBaseDefaultVMul)→(ℓ+m,ℓ,bits) via hA/hB/ht) + LINK 3
--    composedGoodMeasProb_eq_groupFibreSum (= ehComposedCircuit_control_marginal_eq_groupFibreSum on the good
--    branch). This is the ψ (ideal) side of hdevL1. REMAINING for the SAME-OBJECT capstone: STEP 2 (φ = real
--    from-|0…0⟩ circuit output = (A)'s real-side state, via foldIdealStateAtMul_ehInput_eq_initState) + STEP 3
--    (instantiate P := good-indicator·real marginal; discharge hwt via prob_success_weighted_diff_le_two_dist +
--    the GOOD-SUPPORTED joint canonical-partner weight c'_z=c_x·[z=jointIdx(x,kPair x)] — its injective support is
--    the goodPairControls image, already proven in adapter_goodPair_group_fibre_sum_eqAt; the non-good marginal
--    terms vanish on BOTH sides under the good-indicator P, which is the crux, NOT a mechanical plug-in).
--    ★★ STEP 2 NOW PROVEN (EHResourceRealMarginal, #verify_clean): fromZero_marginal_eq_wireLayout_core — for
--    EVERY control x, the LITERAL from-|0…0⟩ REAL circuit marginal (uc_eval(ehTwoBaseAtMulInitGateWithScratch;
--    lifted oracle;bit-rev;QFT) · basis0, measured on the control register) EQUALS the wireLayoutInput CORE
--    marginal over ehTwoBaseAtMulInitState. Extracted (general x) from the from-zero capstone's per-control
--    factoring: the map_qubits-lifted pipeline factors past the 2·(cm+rest) prep scratch (uc_eval_control_register
--    _circuit_kron_vec ×3 + permState_cosetBandSwap_kron_basis0 + colReindex_kron_left) and prob_partial_meas_kron
--    _basis0 strips the clean scratch. With foldIdealStateAtMul_ehInput_eq_initState (ehTwoBaseAtMulInitState =
--    foldIdealStateAtMul(cFlatV wY nY (ehInput),0)), the from-zero marginal = good-pair marginal of (A)'s φ_core-real
--    (adapter_post_qft_pmDist_leAtMul first arg, c=ehInput). So P = the REAL from-|0…0⟩ circuit's marginal is now a
--    CONCRETE object with ehTwoBaseWindowedInPlaceReducedFoldAtMul in it — "P is abstract" is KILLED at the marginal
--    level. STILL OPEN (STEP 3): the P-function over Fin(2^(ℓ+m)) with good-indicator + hwt discharge via
--    prob_success_weighted_diff_le_two_dist at the c'_z=∑_x[x good ∧ jointIdx x=z]c_x PUSHFORWARD weight (reindex by
--    Finset.sum_comm; hc1 needs jointIdx injectivity ⇒ ≤1 term) + (A) pmDist + (B) ⇒ hdevL1; hP1/hQ1 via
--    ∑_z prob_partial_meas(basis z)(Θ)=pmNorm(Θ)²≤1 (marginal-sum, needs a fresh ~25-line lemma) + pmNorm_foldIdeal
--    StateAtMul_le; STEP 4 hdev at dev=4·pmDist ⇒ A=4(nY+nX)=2428 ⇒ cm≈47-51 (loose), pad delta +3..+7 over GE2021's
--    cm≈43.6. hdevL1 NOT yet discharged; capstone NOT yet same-object (honest).
--    §5 — DOES GE2021's ACTUAL cm satisfy hdev?  RESOLVED (proven): totalDeviation=41/2^29≈7.64e-8 is the
--    LINEAR wrap dev (∝1/2^cm), NOT the √-pmDist bound (∝√(1/2^cm)) hdev rides — category difference. GE2021's
--    ACTUAL pad 2^gpad=n²·n_e·1024≈2^43.57 (ge2021_gpad_below_sqrt_threshold) is BELOW the √-threshold cm≥45
--    (hdev_of_sqrt_dev + hdev_rsa2048_sqrt_clears_cm45/_fails_cm44) by <1 bit. BUT the TRUE (linear) dev clears
--    hdev with ~5e4 margin (hdev_holds_at_true_deviation). VERDICT: SAME-OBJECT at GE2021's cm IN TRUTH; the
--    only missing kernel-proof piece is a TIGHTER LINEAR pmDist bound (repo has only the ~1-bit-loose √ form) —
--    NOT the "+8 bits/bigger circuit" the minimal-≥1/16-padding reading suggested.
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.multiRun_prod_dev_le
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.sum_abs_le_two_of_weighted
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resource_multiSeparating_success_ge
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resource_multiSeparating_success_ge_of_weighted
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.resourceSeparatingMassBound_resource
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.ge2021_resourceCircuit_multiRun_separating_end_to_end
#print axioms FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.ge2021_resourceCircuit_multiRun_separating_end_to_end
#check @FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld.composedGoodMeasProb_eq_groupFibreSum
#check @FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld.foldIdeal_post_qft_marginal_eq_composedGoodMeasProb
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealMarginal.fromZero_marginal_eq_wireLayout_core
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_of_sqrt_dev
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_holds_at_true_deviation
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.ge2021_gpad_below_sqrt_threshold
-- ★★★ STEP 3 + STEP 4 NOW CLOSED (EHResourceRealCircuitCapstone, 9 #verify_clean, kernel-clean).  `P := Preg`
--   is the REAL from-|0…0⟩ circuit's canonical-partner Born prob — ehTwoBaseWindowedInPlaceReducedFoldAtMul
--   LITERALLY inside its definition (Preg → Pjoint → phiCoreReal, which carries the fold gate); "P is abstract"
--   is now KILLED at the P-function level, not just the marginal.  STEP-3 engine
--   Pjoint_Qjoint_weighted_diff_le composes prob_success_weighted_diff_le_two_dist (m_dim = the joint pair
--   register divides the core full_dim; pmNorm_phiCoreReal_le / pmNorm_psiCoreIdeal_le discharge the two
--   pmNorm ≤ 1) with lemma (A) adapter_post_qft_pmDist_leAtMul ⇒ |∑c'·Pjoint − ∑c'·Qjoint| ≤ 2·pmDist; then
--   sum_abs_le_two_of_weighted ⇒ full joint L1 ∑|Pjoint−Qjoint| ≤ 4·pmDist (Pjoint_Qjoint_sum_abs_le).
--   STEP-4 reindex Preg_composedGoodMeasProb_sum_abs_le DISCHARGES hdevL1 over Fin(2^(ℓ+m)): off-good both
--   sides vanish; on-good Qjoint(pairIdx)=composedGoodMeasProb (lemma B via Qjoint_pairIdx_eq_composedGoodMeasProb)
--   and pairIdx injects good outcomes into the joint register (kron_vec_high_combine), so the good sum is a
--   subset of the full joint L1.  HEADLINE ge2021_realCircuit_multiRun_separating_end_to_end: the REAL circuit
--   ⇒ (positive separating mass ∧ real ehMultiRecover=d ∧ RSA factors), hdevL1 DISCHARGED, hdev discharged
--   from the √-threshold hcm via hdev_of_sqrt_dev (A=4(nY+nX), B=8·mass·mulNumWin) ⇒ dev=4·pmDist.  Remaining
--   hyps = EHNoWrap + hregime + mechanical fit/schedule + the standard Born facts (hP1/hQ0/hQ1, carried as in
--   the parent) + the coset-pad √-threshold hcm.  cm landed: loose √ bound A=4(nY+nX) ⇒ dev=4·pmDist, so the
--   hdev threshold is ~2 bits looser than the ≥1/16 A=2(nY+nX) form (cm ≈ 47–51 loose; pad delta +3..+7 over
--   GE2021's cm≈43.6).  The TIGHT-bound (EHFoldTightPmDist) same-object refinement is orthogonal/optional.
-- ★★★ STRENGTHENED — the carried Born facts hP1/hQ0/hQ1 are now DISCHARGED (EHResourceRealCircuitUncond, 3
--   #verify_clean, kernel-clean).  Preg_eq_goodMarginal / composed_eq_goodMarginal reconcile Preg and (via
--   lemma B at pairIdx) composedGoodMeasProb to the abstract goodMarginal (EHResourceReindex); its
--   sum_goodMarginal_le_one bounds ∑ goodMarginal ≤ pmNorm² ≤ 1 (the good joint indices x↦x·2^ℓ+kPair x are
--   injective ⇒ a sub-sum of the total marginal, via prob_partial_meas_control_total-style ∑prob = ∑normSq).
--   HEADLINE ge2021_realCircuit_multiRun_separating_end_to_end_uncond: identical conclusion, hP1/hQ0/hQ1 REMOVED,
--   so the ONLY remaining hypotheses are EHNoWrap (sole number-theoretic gap) + hregime + mechanical fit/schedule
--   + the coset-pad √-threshold hcm + the RSA factor structure.  EHResourceReindex.good_weighted_diff_le_two_pmDist
--   is the standalone abstract STEP-3 crux (pushforward weight via Finset.sum_comm + jointIdx injectivity).
--   HONEST scope: P (=Preg) is at the CORE dim over ehTwoBaseAtMulInitState (= the from-|0…0⟩ init state,
--   phiCoreReal_ehInput_eq_initState); EHResourceRealMarginal.fromZero_marginal_eq_wireLayout_core is the proven
--   full-physical prep-scratch strip (prob_partial_meas_kron_basis0), available to weave the LITERAL from-|0…0⟩
--   init-GATE-with-scratch circuit but not yet threaded into the capstone.
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond.ge2021_realCircuit_multiRun_separating_end_to_end_uncond
#check @FormalRV.Audit.GidneyEkera2021.EHResourceReindex.good_weighted_diff_le_two_pmDist
-- ★★★ PHYSICAL from-|0…0⟩ upgrade (EHResourceRealCircuitPhys, 3 #verify_clean, kernel-clean).  P := P_phys is the
--   Born prob of the LITERAL physical circuit uc_eval(ehTwoBaseAtMulInitGateWithScratch ; map_qubits-lifted
--   oracle ; bit-rev ; QFT) · basis0 fullDim — the init GATE from |0…0⟩ WITH the 2·(cm+rest) prep scratch, not
--   just the core init STATE.  P_phys_eq_Preg welds via fromZero_marginal_eq_wireLayout_core (the proven
--   prep-scratch strip, prob_partial_meas_kron_basis0) + phiCoreReal_ehInput_eq_initState, so P_phys = Preg
--   pointwise and the whole _uncond capstone transports.  ge2021_realCircuit_multiRun_separating_end_to_end_phys:
--   SAME conclusion + SAME remaining hyps (EHNoWrap + hregime + mechanical + hcm + RSA factors), re-expressed at
--   the concrete windowing schedule bits:=cm+rest, wX=widthsOf(ℓ+m), wY=widthsOf ℓ.  hcm_satisfiable_witness
--   (norm_num): the pad √-threshold clears at nY+nX=607, mulNumWin=422, s=2, mass=1, cm=51 (+~7 over GE2021's
--   ≈43.6) — hcm is non-vacuous.  SCOPE: EHNoWrap carried as the analytic order-size assumption (not computably
--   dischargeable at ℓ≈1003, so no full small-N instance witness); structural joint-satisfiability by audit.
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys.ge2021_realCircuit_multiRun_separating_end_to_end_phys
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys.hcm_satisfiable_witness
-- ★★★ G4 CLOSED — a GENUINE non-vacuity witness with EHNoWrap PROVEN (EHResourcePhysNonvacuous, 4 #verify_clean,
--   kernel-clean, NO native_decide).  ⚠️ A PRIOR DRAFT was VACUOUS (witnessS ℓ=4,m=2,d=3,r=4 had EHNoWrap=
--   2^6+2^4·3=112≤4 FALSE — conditioning on a false hyp witnesses nothing); DELETED.  The obstruction was the
--   EHWeldSetting order fields (h_r_period/h_r_minimal) at the EHNoWrap-forced scale r≥984, where g^r blows up in
--   Nat form and (g:ZMod N)^r overflows decide's recursion (linear npowRec).  FIX = supply the missing TOOL:
--   `modPow` (structural-fuel repeated squaring, REDUCES under decide) + `modPow_eq` (correctness) + `order_2_3599`
--   (Lucas certificate: orderOf(2:ZMod 3599)=1740 via period 2^1740≡1 ∧ 2^(1740/p)≢1 for each prime p∈{2,3,5,29}
--   of 1740=2²·3·5·29 — the divisor argument rules out proper divisors).  INSTANCE: N=3599=61·59 (a=30,b'=29),
--   ℓ=3,m=6,s=8,d=59, g=2 (r=1740), wEmax=10>ℓ+m (nX=nY=1), wMmax=79>cm+rest (mulNumWin=1), cm=66,rest=12,
--   restDim=257,bits=414.  `hnw_witness : EHNoWrap witnessS` PROVEN by decide (984≤1740).  `ge2021_realCircuit_
--   phys_nonvacuous` takes ZERO hypotheses — ALL ~35 phys-capstone hyps INCLUDING EHNoWrap discharged — yielding
--   the full physical separating success ⇒ the capstone is GENUINELY NON-VACUOUS.  (Reusable modPow+order-cert
--   pattern for any small-N order fact.)
#check @FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.ge2021_realCircuit_phys_nonvacuous
#check @FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.order_2_3599
-- ★★★ G5 — the correctness oracle's SAME-OBJECT Toffoli count welded to the PAPER'S COST STRUCTURE, with the
--   one difference characterized (EHOracleTCountPaperWeld, 3 #verify_clean).  STEP-0: toffoliCount(oracle) =
--   (nY+nX)·2·mulNumWin·(4(wEmax+wMmax)2^(wEmax+wMmax) + 2·bits) [shared Gate.tcount API]; term-by-term vs the
--   paper leading term (2ℓ_exp·n/(g_mul·g_exp))·(2n+2^(g_mul+g_exp)) (main.tex:601): WINDOW COUNT matches
--   (2·ℓ_exp·n/(wEmax·wMmax)), ADDITION 2·bits=2n matches Cuccaro EXACTLY (main.tex:593), LOOKUP differs — repo's
--   4(wEmax+wMmax)·2^(wEmax+wMmax) is 4(wEmax+wMmax)× the paper's Babbush QROM 2^(wEmax+wMmax) (main.tex:594),
--   CONSERVATIVE.  STEP-1: eh_oracle_toffoli_paper_structure (=paper structure, ring re-assoc of the proven
--   count), eh_oracle_lookup_conservative (repo lookup ≥ Babbush), eh_oracle_toffoli_ge_paper_babbush_structure
--   (oracle count ≥ paper's Babbush-structured cost — the repo is AT LEAST as expensive; does NOT achieve the
--   paper's efficiency).  HONEST VERDICT: the paper's 0.3·n³ / 2.58·10⁹ HEADLINE NUMBER is NOT welded to the
--   correctness oracle — it rides a SEPARATE object `modExpAt` (ModExpAtResidueInstance:253), and the correctness
--   oracle's lookup is a genuinely more-expensive circuit.  The paper's cost STRUCTURE + addition + window count
--   ARE welded to the semantic count; the specific number is not.
--   ★ STEP-0 verdict on the Babbush headline weld: the correctness oracle's lookup is `lookupAddAtOf` — a UNARY
--   PER-ENTRY lookup (FormalRV/Arithmetic/UnaryLookup: 2^n entries × ~n-bit AND-cascades ⇒ 28(w)·2^w); the paper's
--   Babbush QROM (2^(wEmax+wMmax), main.tex:594) shares ONE selection tree across all addresses.  Welding the
--   headline needs: (i) build a Babbush QROM gate + correctness + count; (ii) build the lookup-ADDITION composition;
--   (iii) swap it into the oracle + re-prove the fold's semantic correctness on the new circuit (the large re-model).
--   ★★ (i)+(ii) NOW BUILT as a MODULAR REUSABLE gadget: FormalRV/Arithmetic/BabbushQROM/ (+ shim), GENERIC in table
--   T and widths, mirroring the Cuccaro/MeasuredAdder folder+shim convention (7 #verify_clean, axioms ⊆ {propext,
--   Classical.choice, Quot.sound}).  PART A `babbushQROMRead` = the shared depth-nAddr selection tree (2^nAddr−1 CCX
--   split nodes shared across ALL addresses, CX leaf word-copies): `babbushQROMRead_toffoliCount = 2^nAddr − 1`
--   [shared WindowedCircuit.toffoliCount API], `babbushQROMRead_wellTyped`, `babbushQROMRead_word_action` (on a clean
--   input the read XORs T[address] into the word register — real Gate.applyNat funbool induction, 9 decide-witness
--   smoke tests at nAddr=2 for non-vacuity).  PART B `babbushLookupAdd` = read ; Cuccaro add ; reversible uncompute:
--   `babbushLookupAdd_toffoliCount = 2·(2^nAddr − 1) + 2·addWidth` = GE2021's per-window cost (main.tex:706, 2n
--   Cuccaro + shared Babbush read+uncompute), and `babbush_read_uncompute_le_perEntry` (2·(2^w−1) ≤ 4·w·2^w — beats
--   the repo per-entry read by the factor 2·w).  So "the repo has NO Babbush gate" is RESOLVED; the read's ×2 vs the
--   paper's 2^nAddr is the reversible-vs-measurement-uncompute gap (paper uses berry2019 measurement release, 2√).
--   ★★★ PART C — RESOLVED, and the answer is a REDIRECTION (STEP-0 investigation + 6-lens adversarial audit,
--   CONFIRMED first-hand): the marquee 2^w-per-lookup read SCALING is ALREADY welded to full SEMANTIC SUCCESS via
--   the repo's GRAY oracle — the explicit-tree swap is UNNECESSARY (and would be a QUBIT REGRESSION).  Key facts:
--   (1) lookupAddAtOf (WindowedCircuit:78) IS `read T[addr] into addend ; Adder adds ; unread` — read/add separable,
--   and the repo already SWAPS the read via EHGrayOracle.  (2) The Gray read grayLookupReadAt is NOT the per-entry
--   cascade: tcount_grayLookupReadAt = 14·(2^w−1) = 2·(2^w−1) Toffoli/read (babbush2018 Θ(2^w) SHARED unary iteration,
--   Gidney arXiv:1812.00954) at O(w) ANCILLA space (reuses the AND-ladder — NOT O(2^w)).  A factor-w improvement over
--   the faithful oracle's per-entry 4·w·2^w read.  (3) ehMul_from_zero_prepScratch_success_concrete_Gray
--   (EHGrayCapstone:146, #verify_clean) is the FULL from-|0…0⟩ physical SUCCESS capstone on the LITERAL _Gray oracle,
--   SAME 1/8−2(nY+nX)√(4·2·mulNumWin/2^cm) bound + SAME bundle as the faithful capstone, via genuine (non-rfl)
--   state-equality oracle_Gray_acts_eq_on_ehTwoBaseAtMulInitState (_Gray acts IDENTICALLY to faithful on the core).
--   (4) Same-object count ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_toffoliCount = (nY+nX)·2·mulNumWin·(4·(2^w−1)
--   +2·bits), welded to the pmDist bound by _Gray_sameObject_weld.  So the paper's 2^w SCALING (0.3·n³ shape) IS tied
--   to a semantic success theorem on the paper's ACTUAL O(w)-space construction.  MY new BabbushQROM explicit-tree
--   gadget is 2× cheaper/read in Toffoli but O(2^w) ancillas — a clean standalone primitive, but NOT the oracle read
--   (swapping it in would blow up the qubit headline).  NEW weld EHGrayOraclePaperWeld (3 #verify_clean): the Gray
--   count = paper per-window structure at the 2^w read (eh_oracle_Gray_toffoli_paper_structure), Gray read ≤ faithful
--   by factor-w (eh_oracle_Gray_read_le_faithful), Gray oracle ≤ faithful at EVERY schedule (eh_oracle_Gray_toffoli_le
--   _faithful) — so success holds at a strictly lower count.  REMAINING for the EXACT 2.58×10⁹ constant: Gray's read
--   term 4·(2^w−1) vs the paper's ≈2^w is a ≤4× reversible-vs-measurement-uncompute factor (berry2019 appendix C 2√
--   release) — a bounded ARITHMETIC gap, NOT a missing construction and NOT a scaling gap.
--   ★★★ PART D (measurement-uncompute for the EXACT 2.58×10⁹) — STEP-0 GATE VERDICT: (b) HEAVY measured-circuit
--   undertaking, STOPPED at the gate (honoring the factor-≤4-constant guardrail).  Findings (first-hand, authoritative
--   from the repo's OWN honest cost note): (i) the measurement-uncompute BORN-correctness machinery EXISTS + is PROVEN
--   at the DENSITY level (c_eval on ρ) — `measUncompute_eq_reread_on_loaded` / `measWordUncompute_phaseLookup`
--   (Shor/ControlledMeasuredStep, PhaseLookupFixup): the X-measure + classically-controlled phaseLookup fixup channel
--   = the reversible re-read on loaded superpositions.  There is even a full MEASURED Shor capstone family
--   (Shor/Measured*: MeasuredBabbushWindowedShorCapstone, MeasuredEqRevShorFactoring, MeasuredQPE success).  So the
--   atomic "measured ≡ reversible at Born level" is DE-RISKED, not missing.  (ii) BUT the repo's phaseLookup fixup is
--   the UNSPLIT full-cost `2·(2^w−1)` Toffoli (= one Gray read; `toffoliCount_phaseLookupSkeleton`,
--   `tcount_phaseLookupSkeleton_eq_grayRead`) — it only removes the EXIT-half of the 2nd read, achieving NO √ saving.
--   The `O(2^(w/2))`=√(2^w) SPLIT fixup that GE2021 actually charges (one-hot hi-half + CZ-leaf lo-walk) is DESIGNED
--   IN PROSE (PhaseLookupFixup §7) but "deliberately NOT claimed" — a FRESH measured-gate construction + Born-proof.
--   (iii) All measured machinery is SHOR-TRACK (Gidney controlled modmul); the GE2021 EH Gray oracle is a DIFFERENT
--   circuit ⇒ a cross-track measured re-model of the from-|0…0⟩ success capstone.  (iv) Even a full measurement-
--   uncompute on Gray lands at ~2·2^w+2n (removes 2nd read) — still ~2× the paper's 2^w+2n, since Gray's SINGLE read
--   is 2·(2^w−1) (2× the optimal, the Gray-walk overhead); the EXACT 2^w needs ALSO a genuinely-optimal O(w)-space
--   read.  So the exact 2.58×10⁹ = fresh √-SPLIT-fixup + cross-track measured GE2021 success + Gray-walk-×2 close — a
--   multi-round measured-circuit marathon for a ≤4× constant.  HONEST TERMINUS: scaling + cubic shape + order of
--   magnitude WELDED on the reversible Gray oracle (semantic success + same-object 2^w count); the exact constant is
--   modulo the measurement-uncompute √-SPLIT-fixup (atomic Born-correctness proven; the √-fixup + GE2021 transfer are
--   the named, deliberately-unbuilt refinement — arguably beyond faithful-formalization scope for a factor-≤4).
#check @FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld.eh_oracle_toffoli_paper_structure
#check @FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld.eh_oracle_toffoli_ge_paper_babbush_structure
#check @FormalRV.BQAlgo.BabbushQROM.babbushQROMRead_toffoliCount
#check @FormalRV.BQAlgo.BabbushQROM.babbushQROMRead_word_action
#check @FormalRV.BQAlgo.BabbushQROM.babbushLookupAdd_toffoliCount
#check @FormalRV.Audit.GidneyEkera2021.EHGrayCapstone.ehMul_from_zero_prepScratch_success_concrete_Gray
#check @FormalRV.Audit.GidneyEkera2021.EHGrayOraclePaperWeld.eh_oracle_Gray_toffoli_paper_structure
#check @FormalRV.Audit.GidneyEkera2021.EHGrayOraclePaperWeld.eh_oracle_Gray_toffoli_le_faithful
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Pjoint_Qjoint_weighted_diff_le
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Pjoint_Qjoint_sum_abs_le
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Qjoint_pairIdx_eq_composedGoodMeasProb
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Preg_composedGoodMeasProb_sum_abs_le
#check @FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.ge2021_realCircuit_multiRun_separating_end_to_end
#print axioms FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.ge2021_realCircuit_multiRun_separating_end_to_end
-- §6 ROUND-6: the √(nY+nX)≈25× TIGHTER fold pmDist bound SUPERSEDES the loose cm≥45 → SAME-OBJECT at GE2021's cm.
--   EHFoldTightPmDist.pmDist_tight_of_union_agree_off (PROVEN): pmDist_le_of_agree_off ONCE at the UNION bad set
--   (bornWeightOn_biUnion_le ℓ²-subadditivity) ⇒ pmDist ≤ 2√((nY+nX)·coset_ε), factor √(nY+nX) tighter than the
--   coherent per-pass triangle. Threshold drops ~9.25 bits to cm≥36 (hdev_tight_clears_cm36/_fails_cm35;
--   tight_vs_loose_threshold_factor: A²B is (nY+nX)× smaller); GE2021's cm≈43.57 CLEARS (hdev_tight_ge2021_clears,
--   ~7.6-bit margin). STEP-0 verdict CORRECTED (2026-07-14): the clean union-of-EXISTING-per-pass-bad-sets route
--   FAILS (twoCosetDataBadYAtMul not gate-invariant — a wrap at pass k is RELOCATED by later coset multiplications);
--   valid route = HYBRID/pushforward. Prior "build lemma (i): passes are permutation gates" is DISCHARGED by existing
--   infra: Gate.Spec.UCEvalBridge {gateToPerm, uc_eval_basis_agree, uc_eval_eq_permState} + InPlaceComposedMass.
--   bornWeightOn_permState_symm. So FoldTightAgreeOff's AGREE-OFF half is now BUILT (EHFoldHybridAgreeOff below);
--   remaining = the relocated per-pass MASS coupling (ideal/physical trajectories diverge on later wrap sets).
#check @FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist.bornWeightOn_biUnion_le
#check @FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist.pmDist_tight_of_union_agree_off
-- §6b ROUND-13: HYBRID AGREE-OFF ENGINE (EHFoldHybridAgreeOff, 11 #verify_clean, gate-agnostic). physFold/accBad +
--   hybrid_agree_off: if each pass permState(perms k) on ideal k agrees with ideal (k+1) off bad k, then physFold
--   perms t (ideal 0) agrees with ideal t off accBad perms bad t (accBad pushes the running bad set through each
--   new perm and unions the new one). hybrid_pmDist_le feeds pmDist_le_of_agree_off ⇒ pmDist ≤ √(4·W). Discharges the
--   (ii) hybrid-telescoping named in the STEP-0 verdict.
-- §6c ROUND-13 (STEP-0 #1 collapse): hybrid_pmDist_le_of_ideal_mass reduces the TWO final-state mass obligations to
--   ONE — via norm preservation (physFold is a permState isometry: physFold_bornWeightOn_univ) + agree-off, the
--   physical & ideal masses on accBad are EQUAL (bornWeightOn_eq_of_agree_off_of_univ_eq), so only the IDEAL mass
--   (hm2) + the ideal norm residue-invariance (hnorm_ideal: ‖ideal 0‖²=‖ideal t‖²) remain.
-- §6d ROUND-14 (FoldTightAgreeOff TERMINUS, gidney2019 Thm 2.13): accBad_eq_biUnion_relocTo decomposes accBad into the
--   per-pass relocated bad sets (relocTo); bornWeightOn_accBad_le_of_noCompounding PROVES the SUBADDITIVE COMPOSITION
--   (per-pass deviation ≤ cε ⇒ total ≤ t·cε) via bornWeightOn_biUnion_le — this IS Thm 2.13's content. foldTight_pmDist
--   _le_of_noCompounding: pmDist(physFold, ideal t) ≤ 2√(t·cε) [TIGHT √-of-sum form] modulo the ONE named obligation
--   NoCompoundingWraps (per-pass wrap mass survives relocation to the final frame = the frame-preservation gidney2019
--   ASSUMES and GE2021 delegates; carried, NO free instance, like CosetDeviationBound/RunwayWrapDeviation). At t=nY+nX,
--   cε=2·mulNumWin/2^cm this is exactly hdev_tight_ge2021_clears's input ⇒ clears hdev at GE2021's exact cm≈43.6 MODULO
--   NoCompoundingWraps + concrete instantiation (physFold=uc_eval fold + super per-pass agree-off + ideal-norm invariance).
-- §6e ROUND-15 (obligation REDUCED to irreducible core): NoCompoundingWraps splits (noCompoundingWraps_of_framePreserved)
--   into (i) the per-pass IDEAL deviation bornWeightOn(ideal(k+1))(bad k) ≤ cε — in-repo-PROVABLE (exp-superposition lift
--   of idealDataBandTwoAtMul_…mass_le_R) — and (ii) FoldFramePreserved (the ideal wrap mass does not GROW under transport
--   to the final frame = gidney2019 Thm 2.13's frame-preservation, the ONLY delegated part). foldTight_pmDist_le_of_frame
--   Preserved ⇒ the TIGHT 2√(t·cε) bound modulo FoldFramePreserved ALONE (given the per-pass deviation). STEP-0 verdict:
--   the concrete fold IS physFold (uc_eval(fold) = permState composition, via uc_eval_eq_permState + gateToPerm + uc_eval_succ
--   induction — no structural mismatch; passes are pure X/CX/CCX). CONCRETE PART-A instantiation = named mechanical glue
--   (perms def w/ per-k WellTyped; super-level RAW agree-off for hstep; super-level ideal mass for hpp; foldIdealStateAtMul
--   norm invariance for hnorm_ideal) — NOT built (optional pad-shaver, not ground). Loose bound +3-7 pad stands unconditional.
#check @FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.hybrid_agree_off
#check @FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.hybrid_pmDist_le_of_ideal_mass
#check @FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.accBad_eq_biUnion_relocTo
#check @FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.foldTight_pmDist_le_of_noCompounding
#check @FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.foldTight_pmDist_le_of_framePreserved
-- §6f ROUND-16 (CONCRETE PART-A instantiation now BUILT): the §6e "NOT built (optional pad-shaver)" residual is
--   CLOSED at the LITERAL GE2021 multiplicative fold gate ehWindowInPlaceReducedFoldAtMul. EHFoldTightConcrete
--   (4 #verify_clean): concretePerms/concreteIdeal/concreteBad/concreteCε + GLUE-#1 uc_eval_fold_eq_physFold (the
--   physical uc_eval of the folded gate IS physFold concretePerms — induction via uc_eval_succ + uc_eval_eq_permState)
--   + GLUE-#4 concreteIdeal_norm_invariant (ideal total Born weight = ∑ₑ‖c e‖², residue-independent). EHFoldTight
--   ConcreteHstep (1 #verify_clean): concrete_hstep — per-pass AGREE-OFF off the WHOLE union concreteBad (permState
--   concrete perm = uc_eval(pass k) via the fit guard; super acts by linearity; per-e ehWindowInPlaceReducedAtMul_
--   onePass_twoCoset_offBad_univ off each e-footprint ⊆ concreteBad; next residue = targetResidueAtMul_mulResidueV_step).
--   EHFoldTightConcreteHpp (4 #verify_clean): concrete_hpp — per-pass ideal wrap mass ≤ concreteCε (ℓ²-subadditivity
--   bornWeightOn_biUnion_le + per-e collapse bornWeightOn_super_perE_bad + band mass cosetBandStateTwoAtMul_jointWrap
--   Bad2_mass_le).
-- §6g ROUND-17 (HONESTY FIX + fold→TWO-BASE LIFT + hdev BIND). EHFoldTightConcreteCapstone now has BOTH levels:
--   (i) FOLD-LEVEL `ehWindowInPlaceReducedFoldAtMul_pmDist_le_tight` (RENAMED — the prior name overclaimed the level;
--   its object is the general fold ehWindowInPlaceReducedFoldAtMul, NOT the two-base def): = foldTight_pmDist_le_of_
--   framePreserved fed the 3 discharged obligations, physFold rewritten to uc_eval(fold) — pmDist ≤ √(4·(t·concreteCε))
--   MODULO FoldFramePreserved ALONE. (ii) THE GENUINE TWO-BASE `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight`
--   on the CORRECTNESS object (:212) with EH-target endpoint twoBaseFoldIdealTargetStateAtMul (:222) — LIFTED from (i)
--   exactly as the LOOSE bound (:296) does: instantiate t:=nY+nX, w:=concatWidths, mixedSchedule(Inv)V, rewrite endpoint
--   via foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget + coeffs via cFlatV_normSq_sum. Conclusion:
--   pmDist(uc_eval(ehTwoBaseWindowedInPlaceReducedFoldAtMul …)·concreteIdeal 0)(twoBaseFoldIdealTargetStateAtMul …)
--   ≤ √(4·((nY+nX)·((∑ₓ∑ᵧ‖c x y‖²)·(2·mulNumWin/2^cm)))) MODULO FoldFramePreserved ALONE — √(nY+nX)× tighter than loose.
--   (iii) hdev BIND EHFoldTightConcreteHdev.ehTwoBase_tight_dev_clears_hdev_ge2021 (DERIVED by nlinarith, NOT asserted):
--   at nY+nX=607, cm=43, mulNumWin=M≤4096, S=∑‖c‖²≤1 the tight value √(4·(607·(S·(2M/2^43)))) ≤ 4√((2·607·M)/2^43) feeds
--   hdev_tight_ge2021_clears_param (READ-ONLY import) ⇒ 2·dev < (1/2)(1/8)² — hdev CLEARS at GE2021's exact cm≈43.6 on the
--   REAL two-base circuit modulo FoldFramePreserved. (Loose +3-7 pad still unconditional; the tight→capstone swap is the
--   physical-capstone track's coordinated step, NOT done here.)
#check @FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone.ehWindowInPlaceReducedFoldAtMul_pmDist_le_tight
#check @FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight
#print axioms FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight
#check @FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHdev.ehTwoBase_tight_dev_clears_hdev_ge2021
-- CONCRETE-P weld STEP 1 (lemma B) LANDED: the good-control marginal of the FULL wrapped IDEAL state =
-- composedGoodMeasProb (LINK1 adapter_ideal_qft_marginal_group_fibreAtMul ∘ LINK2 groupFibre_width_bridge Fin-cast
-- ∘ LINK3 composedGoodMeasProb_eq_groupFibreSum). Closes the ideal(Q) side of hdevL1. STEP 2 (real from-|0…0⟩
-- marginal = core via prob_partial_meas_kron_basis0 scratch-strip) + STEP 3 (P + hwt good-supported weight) remain;
-- the round-7 "scratch pmDist lift" milestone was a mis-diagnosis (scratch strips at the probability level).
#check @FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld.foldIdeal_post_qft_marginal_eq_composedGoodMeasProb
#print axioms FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld.foldIdeal_post_qft_marginal_eq_composedGoodMeasProb
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_tight_clears_cm36
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.hdev_tight_ge2021_clears
#check @FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass.tight_vs_loose_threshold_factor

-- ── TIER 3B: EXACT ideal coset-encoded QFT control marginal = EH group-fibre sum (PROVEN) ──
#check @FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.ehCosetEncoded_ideal_qft_marginal_finN
#print axioms FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.ehCosetEncoded_ideal_qft_marginal_finN
#check @FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.ehCoset_finN_fibreSum_eq_group_fibreSum

-- ── TIER 3C: PHYSICAL selected-coset off-bad transfer (FRONTIER, off-bad hyps explicit) + naive-eq refutation ──
#check @FormalRV.Audit.GidneyEkera2021.EHSelectedCosetOffBad.ehSelectedCoset_physical_marginal_ge_groupFibre
#check @FormalRV.Shor.SelectedCosetDataRefute.cosetState_ne_basisVector
-- ── TIER 3C progress: EH branch on the ACTUAL lookup-add/coset syntactic circuit (PROVEN, per-branch) ──
#check @FormalRV.Audit.GidneyEkera2021.EHLookupAddCosetBridge.eh_branch_lookupAdd_coset_offBad
#print axioms FormalRV.Audit.GidneyEkera2021.EHLookupAddCosetBridge.eh_branch_lookupAdd_coset_offBad
-- ── TIER 3C progress: SUMMED good-outcome transfer (uniform badY + TOTAL masses; anti-per-outcome) ──
#check @FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.summed_good_outcome_transfer
#check @FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.control_qft_summed_good_transfer
#print axioms FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.control_qft_summed_good_transfer
-- ── TIER 3C progress: exponent-ADDRESSED lookup pass, FULL basis-branch action (PROVEN, one pass) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN.expWindowPassModNOfSafe_basis_branch
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN.expWindowPassModNOfSafe_basis_branch
-- ── TIER 3C progress: the REDUCED-table combined-address layer (canonical offsets, dividerless) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_sum
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_sum
-- ── TIER 3C progress: gate-ACTION theorems for the reduced pass (decode = branch sum; shift map) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_decode_branch_sum
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_decode_branch_sum_acc
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_decode_branch_sum_acc
-- ── TIER 3C progress: STATE-LEVEL one-pass coset off-bad on the ACTUAL gate (uc_eval; mass ≤ numWin/2^cm) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_roundTrip
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_coset_offBad
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_coset_offBad
-- ── TIER 3C progress: CONTROL-INDEPENDENT universal top-wrap bad set (one bad set for all shifts) ──
#check @FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState_univ
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_coset_offBad_univ
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_coset_offBad_univ
-- ── TIER 3C progress: CONTROLLED action by linearity on the actual gate (exponent superposition) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_on_expSuper
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_on_expSuper
-- ── TIER 3C progress: exponent-register kron FACTORIZATION + kron-SWAP + jointIdx reindex BRIDGE ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBandState_eq_kron
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBandSwap
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.permState_cosetBandSwap_kron_apply
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.permState_cosetBandSwap_kron_apply
-- ── TIER 3C HEADLINE: the LITERAL pre-QFT `DataRelabelAgreeOff` on the ACTUAL reduced gate (σ=1) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataBand_offBad
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff
-- ── TIER 3C-A: TOTAL bad-mass bounds (the hm1/hm2 shape `control_qft_summed_good_transfer` consumes) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_phys_badMass
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_ideal_badMass
-- ── TIER 3C-B: the PRE-QFT SUMMED good-outcome transfer (interface check on the actual gate) ──
#check @FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowPassReduced_onePass_pre_qft_summed_good_transfer
#print axioms FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowPassReduced_onePass_pre_qft_summed_good_transfer
-- ── TIER 3C-C: the ARBITRARY-BASE branch-residue one-pass DataRelabelAgreeOff_R (fold-composable step) ──
#check @FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState_univ_base
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff_R
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff_R
-- ── TIER 3C-D: the FOLDED reduced exponent-window oracle (real Gate.seq fold; additive accumulation) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldedExpPass
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldedExpPass_uc_eval_on_basis
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldedExpPass_uc_eval_on_basis
-- ── TIER 3C-E: HONEST ISOLATION — additive fold ≠ multiplicative modexp (the precise remaining gap) ──
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldResidue_succ_eq_sum_mod
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.additive_ne_multiplicative_witness
-- ── TIER 3D — THE MULTIPLICATIVE PIVOT (this round) ──
-- A_R: arbitrary-base (R e < N) total bad-mass bounds + summed transfer (composable multiply-chain step).
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_phys_badMass_R
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_ideal_badMass_R
#check @FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowPassReduced_onePass_pre_qft_summed_good_transfer_R
-- E: the MULTIPLICATIVE recurrence computes the paper group target g^e % N.
#check @FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.mulResidue_eq_modpow
#print axioms FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.mulResidue_eq_modpow
-- C/D: the syntactic in-place MULTIPLY realises the mulResidue step (classical a_k); the addressed
--       (exponent-coherent) in-place multiply is the PRECISE missing primitive (see EHMulStep header).
#check @FormalRV.Audit.GidneyEkera2021.InPlaceMulDataAt.inPlaceMulDataAt_apply
#check @FormalRV.Audit.GidneyEkera2021.EHMulStep.inPlaceMulDataAt_realizes_mulStep
#print axioms FormalRV.Audit.GidneyEkera2021.EHMulStep.inPlaceMulDataAt_realizes_mulStep
-- ── TIER 3D-A — the PAPER-FAITHFUL combined-address IN-PLACE multiply (exponent bits IN the addresses) ──
-- The proven mod-2^bits template (per-basis full-frame, actual gate `expWindowInPlaceOf`):
#check @FormalRV.Shor.WindowedCircuit.expWindowInPlace_correct
-- The REDUCED mod-N (coset) analogue: the fixed exponent-addressed gate (forward leg = ehWindowPassReduced):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_wellTyped
-- ★ REAL SEMANTIC ACTION on the ACTUAL gate (NOT a structural decomposition):
--   [A] pure-layout swap (acc↔y, exponent preserved):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.accYSwap_expMulInputAccOf
--   [B] reduced-INVERSE pass concrete action (negated-inverse coset sum):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInvPassReduced_roundTrip
--   [C] FULL PER-TERM footprint action `expMulInputAccOf acc₀ y e ↦ expMulInputAccOf cleared V e`
--       (both LITERAL % 2^bits, exponent preserved), the EH analogue of inplaceCosetGate_per_term:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term
--   [D] the clearing residue: pass-2 accumulator numerator ≡ 0 (mod N), result register ≡ (g_k^{ek}·y) % N:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_clearing_residue
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_clearing_residue

-- ── TIER 3D-B — the TWO-COSET (both registers coset-represented) in-place multiply (Round 29) ──────────
-- Deliverable A: the clearing residue GENERALIZED to an arbitrary (coset-represented) y (drops y < N):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_clearing_residue_modY
-- Deliverable C: the per-window inverse pairing discharged from the base schedule g_k·g_kinv ≡ 1:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.pow_inv_pairing
-- Deliverable C: the per-term RESIDUES on the actual gate output — result ≡ (g_k^{ek}·y) % N, accumulator ≡ 0:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term_residues
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term_residues
-- ★ Deliverable D: the genuine uc_eval STATE action on the TWO-COSET input (BOTH registers coset, main.tex l.1007):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwo
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwo
-- Deliverable D: the injective PAIRED embedding (both registers recoverable) — the two-register transport device:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.bandEmbed2_injective
-- ★ Round 30 — toward the joint off-bad state theorem:
--   [A] the joint two-register wrap bad set (either coordinate wrap-bad):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.jointWrapBad2
--   [B] the two-coset amplitude classifier (embedded + off-embedded):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_apply_embed2
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_apply_offEmbed2
--   [C] the good-output residues at coset reps (result ≡ (g_k^{ek}·rY)%N, accumulator ≡ 0):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_twoCoset_good_output_residues
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_twoCoset_good_output_residues
-- ★ Round 31 — the JOINT bad-set MASS BOUND is now a PROVED THEOREM (not prose): the ideal product two-coset
-- state's Born mass on jointWrapBad2.image bandEmbed2 is ≤ 2·numWin/2^cm:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_jointWrapBad2_mass_le
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_jointWrapBad2_mass_le
-- and the named coupled-map helpers (Sfwd/Vout/Sinv/Cout/targetResidue) matching the state action exactly:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwo_helpers
-- ★ Round 32/33 — the coupled-map bijection FULLY CHARACTERIZED (both directions):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.sub_mem_cosetWindow
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCoset_good_output_preimage       -- ⟸ existence
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCoset_good_output_preimage_forced -- ⟹ uniqueness
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCoset_good_output_preimage_forced
-- ★ Round 33 — the STATE-LEVEL OFF-BAD AGREEMENT on the actual gate (physical amplitude classifier + agreement):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCoset_phys_apply_embed2
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ
-- ★ Round 34 — the PHYSICAL-side bad-mass bound (the one-pass two-coset off-bad theorem is now COMPLETE:
--   agreement + BOTH masses):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_normalized
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_total_mass_eq
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_phys_badMass_univ
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_phys_badMass_univ
-- ONE-PASS TWO-COSET OFF-BAD: agreement + physical mass + ideal mass all CLOSED on the actual gate.
-- ★ Round 35 — toward the exponent-superposition DataRelabelAgreeOff wrapper:
--   [A] the two-coset exponent superposition objects + gate action by linearity:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwoExpSuperR
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwoExpSuperR
--   [B] the load-bearing exponent-register KRON factorization + data-factor e-independence:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_eq_kron
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.dataBandStateTwo_e_indep
--   the PHYSICAL + IDEAL exponent-superposition kron SUMS (inputs to permState_swap_kronSum_marginal):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.uc_eval_cosetBandStateTwoExpSuperR_eq_kronSum
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwoIdealSuperR_eq_kronSum
-- ★★★ Round 36 — the literal pre-QFT DataRelabelAgreeOff for the two-coset gate is CLOSED (data bad set +
--   data-level off-bad transport + σ=1 assembly):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCosetDataBadY
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.dataBandTwo_offBad_R
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
-- ★★★ Round 37 — the SUMMED two-coset pre-QFT bad-mass bounds + the summed good-outcome TRANSFER are CLOSED.
--   [A] the paired data encoding is injective (reindexes sums over twoCosetDataBadY):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.dataEnc2_injective
--   [B] the footprint→data bad-mass bridge + the two per-branch data masses ≤ 2·numWin/2^cm:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.kron_expBasis_bornWeight_eq_dataMass_Two
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.physDataBandTwo_twoCosetDataBadY_mass_le_R
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.idealDataBandTwo_twoCosetDataBadY_mass_le_R
--   [C] the collapsed physical/ideal marginals (single branch e = bitReverseVal x):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.physMarginal_collapse_R_Two
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.idealMarginal_collapse_R_Two
--   [D] the TWO TOTAL summed bad-mass bounds over the exponent superposition ≤ (∑ₑ‖c e‖²)·(2·numWin/2^cm):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
--   [E] feeding summed_good_outcome_transfer VERBATIM on the ACTUAL reduced in-place gate (σ=1):
#check @FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_summed_good_transfer_R
#print axioms FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_summed_good_transfer_R
-- ★★★ Round 38 — the two-coset POST-QFT summed good-outcome transfer is CLOSED on the SAME gate.
--   [A] the register-order (add_comm) dimension-cast bridges (expTopIdx = eBaseDefault + numExpWin*wE
--       data-first ↔ (a+b)+dimT control-first): dim equality, data-quotient equality, and the joint-index cast:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.postqft_dim_eq
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.postqft_quot_bridge
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.jointIdx_postqft_cast
--   the total-mass transport and the off-bad agreement transport across the cast (both reused for phys+ideal):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.postqft_mass_transport
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.postqft_agree_transport
--   [B+C] the POST-QFT summed transfer on the literal `uc_eval (Gate.toUCom … ehWindowInPlaceReduced …)`
--         and `cosetBandStateTwoExpSuperR` (both under `colReindex` and `uc_eval (liftedTwoRegQFT a b dimT)`),
--         via `control_qft_summed_good_transfer` (NOT a reproof of QFT phase-locality):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.ehWindowInPlaceReduced_onePass_twoCoset_post_qft_summed_good_transfer_R
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.ehWindowInPlaceReduced_onePass_twoCoset_post_qft_summed_good_transfer_R
-- STATUS: for the genuinely TWO-COSET reduced in-place gate, the ONE-PASS layer is now CLOSED end-to-end
-- through the POST-QFT summed good-outcome transfer: off-bad agreement (σ=1) + BOTH total summed masses
-- (each ≤ (∑ₑ‖c e‖²)·2·numWin/2^cm) ⇒ `∑_good ideal_QFT − (ε₁+ε₂) ≤ ∑_good phys_QFT` on the literal
-- `uc_eval (liftedTwoRegQFT a b dimT) · colReindex (…permState cosetBandSwap (uc_eval (…ehWindowInPlaceReduced…)
-- · cosetBandStateTwoExpSuperR)…)`, with a+b = numExpWin*wE (exponent/control), dimT = eBaseDefault (data).
-- ⚠ HONEST CONSTANT: the one-pass penalty is ε₁+ε₂ = 2·(∑ₑ‖c e‖²)·(2·numWin/2^cm) (BOTH total masses are
-- ≤ (∑ₑ‖c e‖²)·2·numWin/2^cm), i.e. effectively 4·numWin/2^cm times the input norm — NOT 2·numWin/2^cm.
-- ★★★ Round 39 — the REAL multi-window MULTIPLICATIVE fold is landed (NOT the additive `foldedExpPass`).
--   B: the multiplicative recurrence weld + per-window schedule-inverse pairing:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.targetResidue_mulResidue_step
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.schedule_pow_inv_pairing
--   C: the LITERAL `(List.range t).foldl (Gate.seq · (ehWindowInPlaceReduced · k)) Gate.I` gate + structure:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_succ
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_wellTyped
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_uc_eval_succ
--   A: the ONE-PASS normSqDist distance ≤ (∑ₑ‖c e‖²)·(4·numWin/2^cm) (= 2W; reusable dataRelabel→distance bridge):
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.normSqDist_le_of_dataRelabel_masses
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReduced_onePass_twoCoset_normSqDist_le
--   D: the ideal residue trajectory + one-step advance:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.foldIdealState
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.foldIdealState_onePass
--   E: the t-PASS DEVIATION BOUND ≤ t·(∑ₑ‖c e‖²)·(4·numWin/2^cm) on the LITERAL folded gate:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_normSqDist_le
#print axioms FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_normSqDist_le
--   F: the single-base specialization — the final ideal residue is `g^e % N`:
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.foldIdealState_eq_modpow_state
-- STATUS: the genuinely multi-window multiplicative in-place oracle is a LITERAL `Gate.foldl`
-- (`ehWindowInPlaceReducedFold`), and running it `t` passes on the initial ideal state deviates from the
-- `t`-th ideal residue trajectory by ≤ t·(∑ₑ‖c e‖²)·(4·numWin/2^cm) (Deliverable E, via triangle + gate
-- isometry + the one-pass distance).  At t = numExpWin the ideal residue is `g^e % N` (F, via
-- `mulResidue_eq_modpow`).  ⚠ HONEST: the one-pass penalty is 4·numWin/2^cm·norm (= 2W, the two-coset
-- ε₁+ε₂ split); the t-pass penalty is t× that.
-- ★★★ Round 40 — the TWO-BASE EH oracle arithmetic + a MEASURED good-outcome bound (PRE-QFT).
--   A: the mixed two-base schedule realises the EH group target `(g^x·y_inv^y) % N`:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.mixedSchedule_pairing
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.window_low
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.window_high
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.mulResidue_mixedSchedule_eq_twoBaseTarget
--   B: flatten the two exponent registers (norm-sum reindex, no shadow state):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.cFlat_normSq_sum
--   C: the LITERAL two-base folded gate + its t-pass deviation ≤ (nE1+nE2)·(∑ₓ∑ᵧ‖c x y‖²)·(4·numWin/2^cm):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.ehTwoBaseWindowedInPlaceReducedFold
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.ehTwoBaseWindowedInPlaceReducedFold_normSqDist_le
--   E (generic): a `normSqDist ≤ δ` bound gives a summed MEASURED good-outcome bound (PRE-QFT):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.measured_good_transfer_of_normSqDist
--   0A/0B (Round 41): the fold ideal state IS the EH-target-indexed two-base state, and the measured transfer
--   is INSTANTIATED to the actual two-base folded gate + that target (fixes the Round-40 "not composed" gaps):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.twoBaseFoldIdealTargetState
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.foldIdealState_mixedSchedule_eq_twoBaseTarget
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.ehTwoBaseWindowedInPlaceReducedFold_measured_good_transfer
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold.ehTwoBaseWindowedInPlaceReducedFold_measured_good_transfer
-- STATUS: the TWO-BASE EH modexp target `(g^x·y_inv^y)%N` is realised by the mixed-schedule multiplicative
-- residue over the concatenated exponent (A); the `nE1+nE2`-pass ideal fold state IS the EH-target-indexed
-- two-base state `twoBaseFoldIdealTargetState` (0A); the literal two-base folded gate carries the t-pass
-- deviation bound (C) AND a MEASURED good-outcome bound on that exact gate + target (0B, PRE-QFT).
-- ★★★ Round 42 — the UNITARY-SAFE `pmDist` deviation chain on the literal two-base folded gate (the
-- QFT-compatible replacement for `normSqDist`).
--   A: the reusable off-bad → `pmDist` bridge (`≤ sqrt(4·W)`) + `pmDist` permutation invariance:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmDist_permState_invariant
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmDist_le_of_dataRelabel_masses
--   the gate `pmDist` isometry (`pmDist_matrix_unitary_invariant` + `uc_eval_unitary_of_wellTyped`):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.gate_uc_eval_pmDist_invariant
--   B: the ONE-PASS two-coset `pmDist` bound on the literal `uc_eval (…ehWindowInPlaceReduced…)`:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehWindowInPlaceReduced_onePass_twoCoset_pmDist_le_R
--   C: the telescoped t-pass + TWO-BASE `pmDist` bound ≤ (nE1+nE2)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm))):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehWindowInPlaceReducedFold_pmDist_le
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_pmDist_le
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_pmDist_le
--   D (core): the deviation SURVIVES the coherent two-register QFT — `pmDist` unchanged after
--   `uc_eval (liftedTwoRegQFT (nE1*wE) (nE2*wE) eBaseDefault)` (TWO independent control IQFTs) on the cast gate:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmDist_colReindex_invariant
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.liftedTwoRegQFT_wellTyped
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_post_qft_pmDist_le
-- STATUS: the two-base folded gate carries a UNITARY-INVARIANT `pmDist` deviation bound (C) AND that bound
-- SURVIVES the coherent two-register QFT (D-core, via `pmDist_matrix_unitary_invariant` +
-- `pmDist_colReindex_invariant` + `pmDist_permState_invariant`) — the key step `normSqDist` could not take.
-- ★★★ Round 43 — the POST-QFT MEASURED good-outcome bound on the literal two-base folded oracle is CLOSED.
--   the good-set probability transfer from `pmDist` + the `pmNorm` invariances (norm survives swap/cast/QFT/gate):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.good_set_diff_le_two_pmDist
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmNorm_permState_invariant
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmNorm_colReindex_invariant
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmNorm_matrix_unitary_invariant
--   THE HEADLINE — `∑_good ideal_QFT − 2·(nE1+nE2)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm))) ≤ ∑_good phys_QFT`
--   on the literal `uc_eval (liftedTwoRegQFT (nE1·wE)(nE2·wE) eBaseDefault) · … ehTwoBaseWindowedInPlaceReducedFold …`:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer
-- STATUS: the actual two-base folded syntactic oracle followed by the coherent two-register QFT has summed
-- good-outcome probability ≥ the ideal (twoBaseFoldIdealTargetState, residues = ehModexpGroupTarget) minus
-- 2·(nE1+nE2)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm))) — a MEASURED post-QFT bound on the literal gate, under
-- the normalization hypotheses `pmNorm (foldIdealState 0) ≤ 1` and `pmNorm (twoBaseFoldIdealTargetState) ≤ 1`.
-- ★★★ Round 44 — Deliverable A: the Round-43 bound is now NORMALIZED (the two `pmNorm ≤ 1` side conditions
--   are DISCHARGED into the single coefficient normalization `∑ₓ∑ᵧ‖c x y‖² ≤ 1`).  Open item (1) is CLOSED.
--   The exp-superposition normalization (cross-`e` orthonormality of `cosetBandStateTwo` via distinct `|e⟩`):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.cosetBandStateTwo_orth
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.pmNorm_cosetBandStateTwoExpSuperR_sq
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.pmNorm_foldIdealState_le
--   THE NORMALIZED HEADLINE — same conclusion as Round 43 but with hypothesis `∑ₓ∑ᵧ‖c x y‖² ≤ 1` ONLY:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer_normalized
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer_normalized
-- ★★★ Round 44 — Deliverable B: the DATA-band encoding `enc r := dataBandStateTwo … 0 r 0 id` is ORTHONORMAL
--   over the finite label type `Fin N` — the `horth` hypothesis `prob_partial_meas_twoRegLabelEncodedQFTMeasState`
--   consumes.  Genuine (NO selected reps): the sesquilinear paired-embedding factorization of the two-coset
--   inner product (`cosetBandStateTwo_inner` — cross analogue of the diagonal Born-weight factor) + `cosetState_inner`:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.cosetBandStateTwo_inner
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.cosetBandStateTwo_inner_delta
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.dataBandStateTwo_orth_finN
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.enc_orth_finN
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.enc_orth_finN
-- ★★  Round 44 — Deliverable C (DATA side): the ideal target factors as `∑ₓ∑ᵧ c x y • kron_vec (enc (ehCosetLabel
--   x y)) (expBasis … branch)` — the data factor is literally the orthonormal `enc` at the group-target label:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.twoBaseFoldIdealTargetState_eq_encKron
-- ★★★ Round 45 — the CONTROL-side weld is CLOSED via the REAL bit-reversal adapter (open item (2) NOW CLOSED).
--   The honest correction is a SYNTACTIC circuit `flatControlBitReverse = map_qubits id (bit_reversal_swaps …)`
--   inserted BEFORE the two-register QFT (`expBasis (a+b) branch = |bitReverseVal branch⟩ ≠ controlBasis` — a
--   genuine bit-reversal, NOT a cast).  A = per-term adapter action; B = ideal encoded-state weld to
--   `twoRegLabelEncodedOracleState`; C = ideal (adapter+QFT) marginal = group-fibre sum; D = physical measured
--   good-outcome bound (adapter-inclusive, `pmDist` unitary-invariant) ≥ group-fibre good prob − Round-44 error:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.flatControlBitReverse_kron_term
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_ideal_encoded_weld
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_ideal_qft_marginal_group_fibre
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_post_qft_pmDist_le
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_post_qft_measured_good_transfer_normalized
--   THE HEADLINE — physical good prob of (folded oracle + bit-reversal adapter + coherent QFT) ≥ group-fibre
--   good prob − 2·(nE1+nE2)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm))), under ∑ₓ∑ᵧ‖c x y‖² ≤ 1:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_post_qft_group_fibre_good_transfer
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_post_qft_group_fibre_good_transfer
-- CLOSED by Round 45 — item (2) (IDEAL two-coset marginal → group-fibre-sum ledger via the real bit-reversal
--   adapter).  The physical measured good-outcome probability of the LITERAL two-base folded oracle followed by
--   the control-front bit-reversal adapter and the coherent two-register QFT is now welded to the existing EH
--   group-fibre ledger (`adapter_post_qft_group_fibre_good_transfer`), under `∑ₓ∑ᵧ‖c x y‖² ≤ 1`.
-- ★★★ Round 46 — the EH-side ≥ 1/8 ingredients + the exact-width BRIDGE toward a physical `≥ 1/8 − error`
--   capstone.  `EHTwoBaseFoldSuccess.lean`.  (A) the EH uniform input is exactly L²-normalized, i.e. it
--   satisfies the Round-45 `hcnorm` (with equality); (B) the EH group-fibre good probability `≥ 1/8` is
--   AVAILABLE from `EHNoWrap` (GE2021 `ℓ = m−20`) via the proven `GroupDominatesEhProb_of_noWrap`; (C) the
--   exact-width bridge `groupFibre_width_bridge` (proved by `subst` on fresh primed widths — NO cast algebra):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.ehInput_normSq_sum_eq_one
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.eh_group_fibre_good_sum_ge_eighth_of_noWrap
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.groupFibre_width_bridge
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.eh_group_fibre_good_sum_ge_eighth_of_noWrap
-- ★★★ Round 47 — THE PHYSICAL `≥ 1/8 − error` SUCCESS CAPSTONE (exact-width) is CLOSED.  For the LITERAL
--   folded two-base oracle + real bit-reversal adapter + coherent two-register QFT on the EH uniform input, the
--   physical good-outcome probability over the good control set is `≥ 1/8 − 2·(nE1+nE2)·√(4·(2·numWin/2^cm))`
--   under `EHNoWrap S`.  (C) `ehInput_hcnorm_eq` (the reviewer's hidden `(2^wE)^nE1 = 2^(nE1·wE)` cast, proved);
--   (A) `goodPairControls` (good-outcome control event); (B) `adapter_goodPair_group_fibre_sum_eq` (good-set
--   group-fibre = EH summed good prob, via `Finset.sum_image` + `groupFibre_width_bridge` per term):
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.ehInput_hcnorm_eq
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_goodPair_group_fibre_sum_eq
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_of_noWrap_exactWidth
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_of_noWrap_exactWidth
-- ★★★ Round 48 — CONCRETE-WIDTH success by EXACT WINDOW TILING (`wE ∣ ℓ+m`, `wE ∣ ℓ`): the width hypotheses
--   of the exact-width capstone are DISCHARGED (`nE1 := (ℓ+m)/wE`, `nE2 := ℓ/wE`, `Nat.div_mul_cancel`; total
--   register = exactly `n_e = m+2ℓ`).  Physical good prob `≥ 1/8 − error` under `EHNoWrap S`:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_post_qft_physical_good_prob_ge_eighth_of_noWrap_exactWindow_of_dvd
#print axioms FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_post_qft_physical_good_prob_ge_eighth_of_noWrap_exactWindow_of_dvd
-- ★ HONEST — register-PADDING (`ℓ+m ≤ nE1·wE`) is INVALID, NOT merely unproven: `qftCtrlAmp a b = kron_vec
--   (IQFT_matrix a·|x⟩)(IQFT_matrix b·|y⟩)` uses the FULL-width inverse QFT; widening `nE1·wE > ℓ+m` widens the
--   IQFT and MOVES the QPE good outcomes to `≈ j·2^(nE1·wE−(ℓ+m))`, off the low-bit `goodPairControls` set.
--   Zeroing off-support COEFFICIENTS does not fix the QFT WIDTH.  The correct concrete paths are exact tiling
--   (above) or a partial-window oracle keeping the register at exactly `n_e`.
-- STILL OPEN (honest, with the EXACT remaining steps):
--   (3) CONCRETE GE2021 for wE ∤ widths: a PARTIAL-WINDOW oracle variant (last window smaller, register kept at
--       exactly `n_e = m+2ℓ`) — NOT register-padding (invalid, see above).  A separate syntactic construction.
--   (4) EH RESTRICTED-SUPPORT discharge of `EHNoWrap S` for concrete GE2021 RSA params (`ℓ = m−20`).
--   (5) FULL SYNTACTIC CIRCUIT FROM |0…0⟩ — the prepared input `foldIdealState … 0` is currently a SEMANTIC
--       two-coset prepared state.  Round 49 Deliverable A (`foldIdealState_zero_eq_kron`) EXPOSES its shape:
--       `foldIdealState … 0 = kron_vec (dataBandStateTwo … 0 1 0) (∑ₑ c e • expBasis e)` — (exponent
--       superposition) ⊗ (two-coset data band, residues 0=accumulator, 1=multiplicand).  REMAINING: a syntactic
--       prep circuit `prepCircuit` with `uc_eval prepCircuit · |0…0⟩ = foldIdealState … 0`, built from
--       (a) Hadamards on the exponent register (→ the uniform `∑ₑ c e • |e⟩` for `ehInput`), and (b) TWO
--       `RunwayPrepCore.cosetStatePrep` circuits (→ `cosetState` at residues 0/1) placed at the accumulator /
--       multiplicand bands, welded to `dataBandStateTwo`'s interleaved `expMulInputAccOf` footprint layout.
--       Then replace `foldIdealState … 0` in the capstone with `uc_eval prepCircuit · basis0`.  A substantial
--       construction (the DATA-band layout weld), partly done:
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_zero_eq_kron
-- ★ Round 50 — the EXPONENT half of the prep is SYNTACTIC: `∑ₑ (1/√2ⁿ)•expBasis n e = uc_eval (npar_H n)·|0…0⟩`
--   (parallel Hadamards; `uc_eval_npar_H_basis0` + the bit-reversal reindex; amplitude matches when
--   `n = numExpWin·wE = 2ℓ+m`).
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.expSuper_uniform_eq_npar_H_prep
-- ★★ Round 51 — the EXPONENT leg is now a FULL-REGISTER CIRCUIT + the data band is a PLACED state, and the
--   exact-window EH input is `uc_eval prep · (dataBand ⊗ |0…0⟩)`:
--   • `expPlacementPrep := map_qubits (·+eBase) (npar_H (numExpWin·wE))` — the Hadamard column lifted onto the
--     exponent register `[eBase, expTopIdx)` — is a real `BaseUCom (eBaseDefault + numExpWin·wE)` circuit, and
--     `expPlacement_kron_weld`: `uc_eval expPlacementPrep · kron_vec data (basis0 (numExpWin·wE))
--         = kron_vec data (∑ₑ (1/√2ⁿ)•expBasis n e)` (data register untouched; `uc_eval_map_qubits_shift_kron_vec`).
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.expPlacement_kron_weld
--   • `dataBandStateTwo_eq_dataEnc2_basisSum` — the two-coset DATA band `dataBandStateTwo … 0 1 0 id` is EXACTLY a
--     uniform `(1/√2^cm)²` superposition of computational-basis states at the placed indices `dataEnc2 … va vy`,
--     over the accumulator (residue 0) and multiplicand (residue 1) coset windows: the exact placed data-coset
--     layout on the actual `expMulInputAccOf` footprint (the target a data-prep circuit must realize).
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_eq_dataEnc2_basisSum
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_apply_dataEnc2
--   • `foldIdealState_zero_eq_expPlacement_prep` / `…_ehInput_exactWindow_eq_expPlacement_prep` — the R48
--     exact-window capstone's LITERAL physical input `foldIdealState … (cFlat wE (ℓ/wE)(ehInput ℓ m)) 0` EQUALS
--     `uc_eval (expPlacementPrep …) · kron_vec (dataBandStateTwo … 0 1 0 id) (basis0 …)`: HALF the from-|0…0⟩ prep
--     (the exponent leg) is now a syntactic circuit acting on |0…0⟩.
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_zero_eq_expPlacement_prep
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_ehInput_exactWindow_eq_expPlacement_prep
--   REMAINING (the hard core): the DATA-band prep circuit `uc_eval dataPrep · |0…0⟩ = dataBandStateTwo … 0 1 0 id`.
-- ★★ Round 52 — the DATA-prep target is now pinned to prep-consumable form (the reviewer's "prove-first" support
--   lemmas): `dataBandStateTwo … 0 1 0 id` is EXACTLY a `(1/√2^cm)²`-uniform superposition over `2^(2·cm)` placed
--   indices `dataEnc2 … (ja·N) (1+jy·N)` (`ja, jy < 2^cm`), and that placement is INJECTIVE (so the target set has
--   cardinality `2^(2·cm)` — the count a window-bijecting permutation gate needs).  This is the concrete
--   pair-index target a `npar_H(2·cm)`-then-permute prep produces.
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_eq_pairIndex_sum
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.pairIndex_injOn
-- ★★ Round 53 — the data-prep circuit is REDUCED to a single window-bijecting gate (reviewer steps 1–2).
--   `uc_eval_gate_on_hOutput_to_basisSum` — the reusable GENERIC arbitrary-target prep lift (generalizes
--   `RunwayPrepCore.uc_eval_gate_on_hOutput`, no cosetState collapse): if `gateToPerm g` bijects the H-window onto
--   ANY target Finset `T`, then `uc_eval (toUCom g) · (npar_H p · |0⟩) = (1/√2^p) • ∑_{t∈T} |t⟩`.
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.uc_eval_gate_on_hOutput_to_basisSum
--   `twoCosetDataTargetSet` (= { dataEnc2 … (ja·N)(1+jy·N) : ja,jy<2^cm }), `twoCosetDataTargetSet_card` (= 2^(2·cm)
--   via pairIndex_injOn), and `dataBandStateTwo_eq_targetSet_uniform` (the data band IS `(1/√2^(2·cm))•∑_T |t⟩`,
--   EXACTLY the generic lift's output shape at p=2·cm) compose to: any gate g with the H-window→target BijOn
--   realizes the data prep.
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_eq_targetSet_uniform
-- ★★★ Round 55 — the CONCRETE layout state weld (the paper-faithful factorization is now a THEOREM):
--   `dataBandStateTwo_layout_weld`: `permState dataLayoutPerm contigTwoCosetUniformState = dataBandStateTwo …
--   0 1 0 id` — the data band IS a layout permutation of an ORDINARY contiguous two-coset uniform state
--   (accumulator residue-0 value ja·N in the low bits, multiplicand residue-1 value 1+jy·N in the next bits),
--   cleanly separating coset prep from footprint placement (Zalka coset rep, GE2021 §2).  Via the R54 permState
--   reindex engine (fed the source→target BijOn, `Fintype.equivOfCardEq`/`Equiv.extendSubtype` à la σ_k) +
--   `dataBandStateTwo_eq_targetSet_uniform`.
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_layout_weld
-- ★★★ Round 56 — the exact-window EH input, factored toward from-|0…0⟩: the R48 capstone's LITERAL input
--   `foldIdealState … (cFlat wE (ℓ/wE)(ehInput ℓ m)) 0` = `uc_eval (expPlacementPrep …) · kron_vec (permState
--   dataLayoutPerm contigTwoCosetUniformState) (basis0 …)` — exponent leg a REAL Hadamard circuit on |0…0⟩, data
--   leg the PLACEMENT (a basis permutation `permState dataLayoutPerm`, NOT yet a syntactic gate — see honesty
--   note) of the ordinary contiguous two-coset uniform state.  Composes R51 exponent placement + R55 layout weld.
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_ehInput_exactWindow_eq_expPlacement_layout
-- ★ THEORY FRAMING (GE2021 §2, Zalka coset rep; Gidney 2019 approximate encoded permutations).  Coset-state
--   preparation is theoretically STANDARD and its cost is NEGLIGIBLE in GE2021 (main.tex l.1007: the quantum part
--   begins by preparing coset zero/one with runways, a negligible step).  The from-|0…0⟩ syntactic prep is a
--   layout/engineering weld, NOT a GE2021 theoretical obligation, and must NOT dominate the proof plan; the
--   resource-counted object is the WINDOWED lookup-add modular-exponentiation core (exponent qubits as lookup
--   ADDRESS bits, 1905.07682 l.443), NOT a bespoke prep permutation.  The paper-faithful prep route is: prepare
--   ORDINARY coset registers (reuse `RunwayPrepCore.cosetStatePrep`), then a LAYOUT PERMUTATION placing them into
--   the `expMulInputAccOf` footprint — do NOT force coset preparation to happen inside the interleaved Cuccaro
--   layout.  DONE (Round 55): the state weld `permState dataLayoutPerm contig = dataBandStateTwo` (Goal C above).
--   ★ HONESTY (reviewer P1): the current `dataLayoutPerm` is an ARBITRARY basis permutation (`Fintype.equivOfCardEq`
--   / `Equiv.extendSubtype`), NOT a proved wire permutation / SWAP network; nothing proves it ancilla-free or
--   gives a syntactic gate — do NOT resource-count it.  REMAINING (gate-level prep): a specific WIRE-permutation
--   `dataLayoutPerm` + its index theorem `dataLayoutPerm.symm (contigIdx ja jy) = dataEnc2 … (ja·N)(1+jy·N)`
--   (ancilla-free ONLY if this is proven — currently unproven), and the contiguous-source `cosetStatePrep` reuse
--   (with the top-bits-scaled vs low-bits layout reconciliation).
-- ★★ Round 57 — the concrete GE2021 PARTIAL-WINDOW width gap (the paper scans gexp∈{4,5,6}, main.tex l.1082;
--   real widths have wE∤(ℓ+m)/wE∤ℓ → a PARTIAL final exponent window; register PADDING was correctly rejected
--   (widens the coherent QFT, R48).  `EHPartialWindow` lands the VARIABLE-WIDTH windowed-exponentiation
--   arithmetic core (generalizes WindowedArith.windowed_expansion / windowed_exp from a fixed `wE` to a width
--   SCHEDULE `w : ℕ→ℕ`): `windowedExpansionV` (x = ∑ windowV·2^offset), `windowedExpV` (g^x = ∏ g^(windowV·2^offset)),
--   `windowedExpV_modProduct` (modular per-base core), and the no-dummy schedule (round 58) `widthsOf`/
--   `prefixW_widthsOf` keeps the register at EXACTLY `L` bits, NOT padded — precisely why partial windows are
--   the correct fix.  (Round 57's `partialWidths`/`prefixW_partialWidths` are superseded by round 58's `widthsOf`,
--   which avoids the zero-width final window.)
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpV
-- ★★ Round 58 — the TRUE partial-window schedule (no zero-width dummy pass) + the VARIABLE-WIDTH two-base residue
--   THEOREM.  `widthsOf`/`numWindows` (partial last window ONLY when L%wE≠0; `widthsOf_pos_le`: every consumed
--   width 0<·≤wE; `prefixW_widthsOf`: register EXACTLY L bits; `widthsOf_exact`: recovers full windows when wE∣L).
--   HEADLINE `mulResidueV_mixedSchedule_eq_twoBaseTarget`: the variable-width mixed schedule (concatWidths w₂ w₁ nY,
--   mixedScheduleV base^(2^prefixW), mulResidueV over windowV) over `x·2^LY + y` = `ehModexpGroupTarget g y_inv N x y`
--   for ANY widths (partial finals included) — the partial-window analogue of EHTwoBaseFold's fixed-wE residue,
--   via Finset.prod_range_add + windowedExpV + windowV_concat_low/high.
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.mulResidueV_mixedSchedule_eq_twoBaseTarget
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_widthsOf
-- ★★★ Round 59 — CROSSED INTO THE SYNTACTIC GATE + the forward/inverse pairing.  `mixedInvScheduleV` +
--   `mixedScheduleV_pairing` (variable-offset self-inverse `mixedScheduleV·mixedInvScheduleV ≡ 1 mod N`, via
--   `pow_inv_pairing_gen` at ANY offset `2^(prefixW wC k)`).  `copyWindowAtV_places_windowV` (HEADLINE): the
--   FIXED-footprint variable-OFFSET copy `copyWindowAt (w k) (eBase + prefixW w k) 0 wM` makes lookup-address bit
--   `wM+i` equal `(windowV w e k).testBit i` — a `Gate.applyNat` theorem reducing the variable-offset address
--   digit to the arithmetic `windowV` (local window 0 → no per-pass layout shift; unused address bits stay clean).
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.copyWindowAtV_places_windowV
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.mixedScheduleV_pairing
-- ★★★ Round 60 — the SYNTACTIC variable-offset STEP `Gate` + its structure.  `expWindowStepOfAt` (the
--   fixed-footprint 5-gate variable-offset step: exp window copied as `copyWindowAt wk (eBase+eOff) 0 wM`, LOCAL
--   window 0 → no per-pass layout shift, lookup width FIXED wEmax+wM) + `expWindowStepOfAt_wellTyped` (a real
--   theorem about the new Gate).  `copyWindowAtV_clean_high` (unused high address bits stay clean, for the fixed
--   lookup).  `expTableModNV` + `expTableModNV_row_windowV` (variable-width reduced table + row `(g_k^(windowV w e
--   k)·(2^wM)^j·v)%N`, `% 2^wk` masks unused high bits).
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_wellTyped
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expTableModNV_row_windowV
-- ★★★ Round 61 — the STEP BRANCH-SUM `Gate.applyNat (expWindowStepOfAt …)` (exact-width case, by reduction).
--   `copyWindowAt_reindex` (window j from srcBase = window 0 from srcBase+j·w) ⟹ `expWindowStepOfAt_exact_eq`
--   (at wEmax=wk=wE, eOff=k·wE, `expWindowStepOfAt` = the proven `WindowedExpStep.expWindowStepOf`) ⟹
--   `expWindowStepOfAt_exact_branch_step`: `Gate.applyNat (expWindowStepOfAt A wE wE wM T … (k·wE) j) g` advances
--   the `ExpStepInv` accumulator by `c·(2^wM)^j·window wM y j` (the lookup row), by reuse of `expStepInvT_step`.
--   The contract now carries `hwk : wk ≤ wEmax` (exp-address bits fit the fixed lookup region).
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_exact_branch_step
-- ★★★ Round 62 — the GENUINELY VARIABLE-WIDTH (`wk < wEmax`) step branch-sum + PASS + reduced wrapper.  Status,
--   separated per the review:
--     (62a) exact-width compatibility — CLOSED at round 61 (`expWindowStepOfAt_exact_branch_step`, above).
--     (62b) genuine `wk < wEmax` STEP branch-sum — CLOSED: `expWindowStepOfAt_branch_step` is the real ~450-line
--           `expStepInvRow_step` re-derivation over the NEW variable-width invariant `ExpStepInvV` (+ input
--           `expMulInputOfV`, + `expStepInvV_init`), with the variable copy `copyWindowAt (w k) (eBase+prefixW w k)
--           0 wM`, the digit `windowV w e k`, and the extra `[wM+wk, wM+wEmax)` clean-address zone — NOT a defeq
--           reduction to the fixed step.  Concrete reduced row: `expWindowStepOfAt_reducedRow_branch_step`.
--     (62c) PASS FOLD — CLOSED: `expWindowPassOfAt` + `expWindowStepOfAt_fold_acc` (generic branch-sum) +
--           `expWindowPassOfAt_decode_branch_sum_acc` (augend readout `.2.2.2`).
--     (62d) REDUCED WRAPPER — CLOSED: `ehWindowPassReducedAt` + `ehWindowPassReducedAt_wellTyped`
--           (via shared `wellTyped_foldl_seq_range`) + `ehWindowPassReducedAt_decode_branch_sum_acc` (running sum
--           `∑_{l<numWin} (g_k^(windowV w e k)·(2^wM)^l·window wM y l) % N`).
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_branch_step
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowPassOfAt_decode_branch_sum_acc
#check @FormalRV.Audit.GidneyEkera2021.EHPartialWindow.ehWindowPassReducedAt_decode_branch_sum_acc
--   ★ HONESTY (Round 63 anti-overclaim): Round 62 closed ONLY the variable-width FORWARD reduced pass (+ its
--   well-typedness/decode branch-sum).  It did NOT establish partial-window semantic correctness of the oracle;
--   that stays OPEN until the in-place two-coset off-bad / pmDist / QFT ≥1/8 chain is rebuilt at the
--   variable-width footprint.
-- ★★★ Round 63 — the ACTUAL variable-width IN-PLACE reduced multiply gate (EHWindowInPlaceReducedAt.lean).
--   `ehWindowInPlaceReducedAt = ehWindowPassReducedAt ; accYSwap ; (inverse reduced pass)` — the paper-faithful
--   `expWindowInPlaceOf` pattern at the variable-width footprint (fixed `wEmax+wM` workspace, local width `w k`,
--   offset `prefixW w k`), the variable analogue of `EHWindowInPlaceReduced.ehWindowInPlaceReduced`.
--   **[0]** hygiene above.  **[A]** `expTableInvModNV` (reduced canonical inverse table, `% 2^wk`) + row +
--   `ehWindowInvPassReducedAt_roundTrip` (inverse-pass decode branch-sum = runningSum of the negated-inverse
--   coset constant).  **[B]** `ehWindowInPlaceReducedAt` + `ehWindowInPlaceReducedAt_wellTyped` (fully
--   discharged via `lookupAddAtOf_cuccaro_wellTyped` + `wellTyped_foldl_seq_range` + `accYSwap_cuccaro_wellTyped`).
--   **[C]** `ehWindowInPlaceReducedAt_per_term` — on the ACTUAL `Gate.applyNat (ehWindowInPlaceReducedAt …)`,
--   `expMulInputAccOfV acc₀ y e ↦ expMulInputAccOfV cleared V e`, both values LITERAL `% 2^bits`, EXPONENT
--   preserved.  **[D]** `ehWindowInPlaceReducedAt_per_term_residues` — result `V ≡ (g_k^(windowV w e k)·y) % N`,
--   cleared accumulator `≡ 0 (mod N)` (via `pow_inv_pairing` / `mixedScheduleV_pairing` + `mod_inv_cancel_identity`).
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_per_term
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt.ehWindowInPlaceReducedAt_per_term_residues
--   ★ HONESTY (Round 64 anti-overclaim): Round 63 closed the per-term `Gate.applyNat (ehWindowInPlaceReducedAt …)`
--   semantics ONLY (over the variable footprint `expMulInputAccOfV`).  `numWin * wM = bits` remains a
--   MULTIPLICATION-window exactness assumption (Round 63/64 fixed the EXPONENT partial windows, NOT the
--   multiplication-window scan gmul ∈ {4,5,6}).
-- ★★★ Round 64 — the ONE-PASS variable-width TWO-COSET STATE layer (EHWindowInPlaceTwoCosetAt.lean).  The
--   genuine `uc_eval (Gate.toUCom … (ehWindowInPlaceReducedAt …))` action on a two-coset state + the off-bad
--   AGREEMENT + BOTH bad-masses, the variable-width analogue of `EHWindowInPlaceTwoCoset` (reusing its generic
--   `sub_mem_cosetWindow`/`off_bad_ge` + Born infrastructure).  ALL Deliverables A–D landed:
--   **[A]** `cosetBandStateTwoAt`, `bandEmbed2At`+`_injective`, classifier `cosetBandStateTwoAt_apply_embed2`/
--   `_offEmbed2`, `dataEnc2At`, `twoCosetDataBadYAt`.  **[B]** `ehWindowInPlaceReducedAt_on_cosetBandStateTwo` —
--   the genuine uc_eval state action (ONE `uc_eval_toUCom_acts_on_basis` + Round-63 `…_per_term`).  **[C]**
--   `SfwdAt`/`SinvAt`/`VoutAt`/`CoutAt`/`targetResidueAt` + coupled inverse `twoCoset_good_output_preimageAt`
--   (⟸) / `_forcedAt` (⟹) + `ehWindowInPlaceReducedAt_onePass_twoCoset_offBad_univ` (the entrywise AGREEMENT on
--   the actual gate).  **[D]** ideal mass `cosetBandStateTwoAt_jointWrapBad2_mass_le` (≤ 2·numWin/2^cm) +
--   `_normalized` + `_total_mass_eq` (unitarity) + `ehWindowInPlaceReducedAt_onePass_twoCoset_phys_badMass_univ`.
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_on_cosetBandStateTwo
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_onePass_twoCoset_offBad_univ
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_onePass_twoCoset_phys_badMass_univ
-- ★★★ Round 65 — the exponent-superposition wrapper + the literal pre-QFT `DataRelabelAgreeOff` (same file).
--   `numWin * wM = bits` remains the MULTIPLICATION-window exactness assumption.  **[A/B]** the exponent-register
--   KRON factorization of the ACTUAL gate action: `cosetBandStateTwoExpSuperRAt`/`…IdealSuperRAt`/`physDataBandTwoAt`/
--   `dataBandStateTwoAt` + `f_to_vec_footprint_kronV` + `cosetBandStateTwoAt_eq_kron` +
--   `ehWindowInPlaceReducedAt_on_cosetBandStateTwo_kron` + `uc_eval_cosetBandStateTwoExpSuperRAt_eq_kronSum` (+ ideal
--   kron-sum).  **[C] HEADLINE** the kron-SWAP machinery (`cosetBandSwapV`/`cosetBand_quot_eqV`/
--   `permState_swap_kronSum_marginalV`/`combIdxV`/`bandEmbed2At_val`) + `dataBandTwoAt_offBad_R` +
--   `ehWindowInPlaceReducedAt_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R` — the literal `DataRelabelAgreeOff`
--   (σ=1) on the ACTUAL `uc_eval (Gate.toUCom … ehWindowInPlaceReducedAt …)` state (not an abstract state).
--   **[D-partial]** per-branch data masses `physDataBandTwoAt_twoCosetDataBadYAt_mass_le_R` /
--   `idealDataBandTwoAt_twoCosetDataBadYAt_mass_le_R` (≤ 2·numWin/2^cm) + `kron_expBasis_bornWeight_eq_dataMass_TwoAt`.
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.physDataBandTwoAt_twoCosetDataBadYAt_mass_le_R
-- ★★★ Round 66 — the SUMMED pre-QFT bad masses + the ONE-PASS pmDist bound on the ACTUAL gate (same file).
--   Port of the fixed-width R37/R42 pattern to the `At` layer (`numWin*wM=bits` still the mul-window assumption).
--   Marginal collapses `physMarginal_collapse_R_TwoAt`/`idealMarginal_collapse_R_TwoAt` (via `expBasis_sum_collapse`)
--   + `sum_cast_twoCosetDataBadYAt` + the summed bad masses `…_pre_qft_{phys,ideal}_badMass_R`
--   (both ≤ (∑ₑ‖c e‖²)·(2·numWin/2^cm)) → HEADLINE `ehWindowInPlaceReducedAt_onePass_twoCoset_pmDist_le_R`:
--   `pmDist (uc_eval (Gate.toUCom … ehWindowInPlaceReducedAt …) · cosetBandStateTwoExpSuperRAt) idealSuperR ≤
--   sqrt(4·((∑ₑ‖c e‖²)·(2·numWin/2^cm)))` on the ACTUAL gate, via the GENERIC
--   `EHTwoBaseFoldPmDist.pmDist_le_of_dataRelabel_masses` + `pmDist_permState_invariant`.
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt.ehWindowInPlaceReducedAt_onePass_twoCoset_pmDist_le_R
-- ★★★ Round 67 — the variable-width multiplicative FOLD + its t-pass pmDist telescope (EHWindowInPlaceFoldAt.lean).
--   `numWin*wM=bits` stays the mul-window exactness assumption; no QFT, no resource counting.  `ehWindowInPlaceReducedFoldAt`
--   (literal `List.foldl` of `ehWindowInPlaceReducedAt` over windows k, base gSchedule k/inverse ginvSchedule k, width w k)
--   + `_succ`/`_wellTyped`/`_uc_eval_succ`; ideal trajectory `foldIdealStateAt` (residue `mulResidueV w gSchedule N e t`)
--   + `targetResidueAt_mulResidueV_step`/`mulResidueV_lt`/`foldIdealStateAt_onePass`.  HEADLINE
--   `ehWindowInPlaceReducedFoldAt_pmDist_le`: the t-pass deviation of the LITERAL folded gate from the ideal residue
--   trajectory ≤ t·sqrt(4·((∑ₑ‖c e‖²)·(2·numWin/2^cm))), via pmDist_triangle + gate_uc_eval_pmDist_invariant + the R66
--   one-pass bound + foldIdealStateAt_onePass (unitary-safe pmDist).
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_pmDist_le
-- ★★★ Round 68 — the TWO-BASE variable-width specialization of the fold (same file EHWindowInPlaceFoldAt.lean).
--   `numWin*wM=bits` stays the mul-window assumption; no QFT, no resource counting.  `cFlatV` (flatten (x,y) by
--   e=x·2^LY+y) + `cFlatV_normSq_sum`; `ehTwoBaseWindowedInPlaceReducedFoldAt` (fold over `concatWidths wY wX nY`
--   + `mixedScheduleV`); `twoBaseFoldIdealTargetStateAt` (per-branch residue = `ehModexpGroupTarget g y_inv N x y`);
--   `foldIdealStateAt_mixedSchedule_eq_twoBaseTarget` (the ideal fold state IS the EH target, via
--   `mulResidueV_mixedSchedule_eq_twoBaseTarget` + the `cFlatV` reindex).  HEADLINE
--   `ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le`: `pmDist (uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFoldAt)
--   · idealState 0) (twoBaseFoldIdealTargetStateAt) ≤ (nY+nX)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm)))` — the two-base
--   pmDist bound on the LITERAL gate, ideal side `ehModexpGroupTarget`; instantiates the R67 t-pass telescope at t=nY+nX.
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.foldIdealStateAt_mixedSchedule_eq_twoBaseTarget
#check @FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le
-- ★★★ Round 69 — the variable-width adapter/post-QFT pmDist TRANSPORT (EHTwoBaseFoldAdapterAt.lean).  The Round-68
--   two-base pmDist bound survives `permState (cosetBandSwapV)` + `colReindex (adapterDim_eqV)` + the coherent
--   two-register QFT `liftedTwoRegQFT LX LY dataDim` (and additionally the REAL front bit-reversal
--   `flatControlBitReverse`), all common unitary/column-reindex layers — so the bound carries over verbatim to the
--   post-QFT states, still on the LITERAL `uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFoldAt …)` gate.
--   Only the pmDist-transport half (reviewer Deliverable E); the ideal encoded-weld / group-fibre-marginal /
--   good-transfer half (Deliverables C/D/F) is the next round.
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt.adapterDim_eqV
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt.ehTwoBaseWindowedInPlaceReducedFoldAt_post_qft_pmDist_le
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt.adapter_post_qft_pmDist_leAt
-- ★★★ Round 70 — the variable-width ideal encoded weld + coherent-QFT group-fibre marginal + physical
--   good-outcome transfer, and the PARTIAL-WINDOW ≥1/8−error success capstone.  Deliverables A/B (EncAt),
--   C/D/E (AdapterWeldAt, + NormAt norm bounds), F (SuccessAt).  The measured-control statistics of the ideal
--   partial-window oracle — after the honest bit-reversal adapter + coherent QFT — equal the EH group-fibre sum
--   (D); the physical good prob of the LITERAL folded gate ≥ EH group-fibre good prob − error (E); and, choosing
--   `widthsOf`, ≥ 1/8 − 2·(nY+nX)·√(4·(2·numWin/2^cm)) under `EHNoWrap S` with NO window-divisibility (F).
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt.encAt_orth_finN
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt.twoBaseFoldIdealTargetStateAt_eq_encKron
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt.pmNorm_foldIdealStateAt_le
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.adapter_ideal_encoded_weldAt
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.adapter_ideal_qft_marginal_group_fibreAt
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.adapter_post_qft_group_fibre_good_transferAt
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAt
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindow
-- ★★★ Round 71 — attack the NEXT paper-mismatch blocker: the MULTIPLICATION-window exactness `numWin*wM=bits`
--   (GE2021 scans gmul∈{4,5,6}, so wM∤bits in general).  Deliverable 0: public canonical capstone wrapper
--   (`…_partialWindow_canonical`, exponent schedules fixed to widthsOf internally, hbits kept explicit).
#check @FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindow_canonical
-- Deliverable A — DEPENDENCY AUDIT of `hbits : numWin*wM=bits` (parallel-subagent audit; EHPartialWindow forward
--   pass is ALREADY width-generic, ZERO hbits uses).  The genuine uses reduce to TWO sites in
--   EHWindowInPlaceReducedAt.lean, plus one dead parameter:
--     • USE#1 (ROOT, deepest, bucket[1] layout/embedding): `accYSwapV_expMulInputAccOfV` line 200 —
--       `encodeReg_at … (numWin*wM) v i (by omega)` needs `i<numWin*wM` from `i<bits`; the acc↔y swap physically
--       IDENTIFIES the `bits`-wide augend with the `numWin*wM`-wide encodeReg y-register.  The ONLY place the two
--       register widths are fused; everything else is downstream.
--     • USE#2 (derived, bucket[3]/[4] normalization+lookup): `_per_term_residues` line 496 —
--       `h2bits : (2^wM)^numWin = 2^bits` (via hbits) feeds the residue/fit bounds (foldShift_modEq_mul,
--       idealAcc_cosetWindowConst): reconciles the `%2^bits` modulus with the window-range product.
--     • DEAD: `ehWindowInPlaceReducedAt_wellTyped` declares hbits but never uses it (well-typedness is
--       width-generic — survives a partial-mul relaxation untouched).  `_per_term` is pure pass-through to USE#1.
--   SMALLEST layer to generalize first = bucket[1] the accYSwap leg; under a partial-mul tiling the y-register
--   becomes `bits`-wide (= prefixW(widthsOf bits wMmax)nMul via prefixW_widthsOf), so USE#1 collapses to `bits=bits`
--   and USE#2's product identity becomes ∏_j 2^(mulWidths j)=2^bits (both provided by Deliverable B below).
-- Deliverable B — MULTIPLICATION partial-window arithmetic (new file EHMulPartialWindow.lean, reuses the generic
--   width-schedule core): mulWidths:=widthsOf bits wMmax / mulNumWin:=numWindows bits wMmax; prefixW_mulWidths
--   (=bits, NO wMmax∣bits); prod_pow_mulWidths (∏_j 2^(mulWidths j)=2^bits — the USE#2 generalization); mulDigit_lt;
--   mulWindowedExpansion.  Deliverable C — the SYNTACTIC multiplicand copy `copyMulWindow_places_mulDigit` /
--   `_clean_high` (Gate.applyNat on the REAL copyWindowAt: places `windowV mulWidths y j` into the low lookup
--   address, unused high bits clean; instantiations of the generic R59/R60 exponent-copy theorems).  Deliverable D
--   (arithmetic) — the variable-mul reduced table `expTableModNMul` + `expTableModNMul_row_actual` (the row selected
--   by ACTUAL address bits = canonical `(g_k^windowV · 2^(offset j) · windowV_mul_digit) mod N`) + `expTableModNMul_lt` (<N).
#check @FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.prefixW_mulWidths
#check @FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.prod_pow_mulWidths
#check @FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.mulWindowedExpansion
#check @FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.copyMulWindow_places_mulDigit
#check @FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.copyMulWindow_clean_high
#check @FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.expTableModNMul_row_actual
-- ★★★ Round 72 — BUILD the circuit object that removes `numWin*wM=bits` at its Round-71-audited ROOT (USE#1,
--   the acc↔y `accYSwap` leg).  New file EHMulFootprint.lean.  Deliverable A: the BITS-WIDE footprint
--   `expMulInputAccOfVMul` (y/multiplicand register is `bits` wide, NOT `numWin*wM`; NO `numWin` parameter) +
--   its accumulator/y/exponent/off-augend readouts.  Deliverable B (MAIN): the swap leg
--   `accYSwapVMul_expMulInputAccOfVMul` — a `Gate.applyNat` theorem on the REAL `accYSwap cuccaroAdder (wEmax+wM)
--   bits` gate mapping `…acc₀ y e ↦ …y acc₀ e`, carrying NO `hbits` (the y-readout `encodeReg_at … bits … i hi`
--   uses `i<bits` DIRECTLY; both swapped fields are now `bits`-wide).  Deliverable C: the variable-mul step
--   `expWindowStepOfAtMul` (multiplicand window width `mulWidths bits wMmax j` at offset `prefixW mulWidths j`,
--   exponent window `w k` at dest `wMj`, fixed lookup width `wEmax+wMmax`, table `expTableModNMul`) + wellTyped +
--   selected-row (the concatenated address `windowV mulWidths y j + 2^(mulWidths j)·windowV w e k` selects the
--   canonical `<N` reduced row, via `expTableModNMul_row_actual`).
#check @FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expMulInputAccOfVMul_y
#check @FormalRV.Audit.GidneyEkera2021.EHMulFootprint.accYSwapVMul_expMulInputAccOfVMul
#check @FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expWindowStepOfAtMul_wellTyped
#check @FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expWindowStepOfAtMul_selected_row
-- ★★ Round 73 Deliverable A — the POST-COPY lookup-address DECODE on the REAL copy gates: after the two copies
--   of `expWindowStepOfAtMul` on a clean-address footprint encoding y at yBase / e at eBase, the lookup address
--   decodes to the CONCATENATION (bits [0,mulWidths j) = windowV mulWidths y j; bits [mulWidths j, +w k) =
--   windowV w e k; higher bits clean).  A Gate.applyNat theorem (copyMulWindow_places_mulDigit +
--   copyWindowAtV_places_windowV welded by copyWindowAt_frame), NOT table arithmetic — the circuit→address bridge.
#check @FormalRV.Audit.GidneyEkera2021.EHMulFootprint.expWindowStepOfAtMul_postcopy_decode
-- ★★★ Round 74 — the FULL variable-multiplication-window STEP BRANCH-SUM (EHMulStep.lean).  The bits-wide
--   variable-mul invariant `ExpStepInvVMul` (over `expMulInputOfVMul`, block base `1+2*(wEmax+wMmax)`, y-register
--   width `bits`, NO `numWin`), its `ExpStepInvVMul_init`, and the HEADLINE `expWindowStepOfAtMul_branch_step` —
--   a `Gate.applyNat (expWindowStepOfAtMul …)` theorem advancing the accumulator by the table ROW at the
--   concatenated address `windowV mulWidths y j + 2^(mulWidths j)·windowV w e k` (table-generic via `hrow`;
--   discharge with `expTableModNMul_row_actual` to `(g_k^windowV·2^(prefixW mulWidths j)·windowV mulWidths y j)%N`),
--   preserving the bits-wide y/exponent registers, with **NO `hbits : numWin*wM=bits`**.  A faithful port of the
--   Round-62 `expWindowStepOfAt_branch_step` (7 sub-gates), splitting the address at the VARIABLE `mulWidths j`
--   and reading the mul digit from the `bits`-wide y-register via `windowV_testBit`.
#check @FormalRV.Audit.GidneyEkera2021.EHMulStep.ExpStepInvVMul_init
#check @FormalRV.Audit.GidneyEkera2021.EHMulStep.expWindowStepOfAtMul_branch_step
-- ★★★ Round 75 — the hbits-free variable-mul REDUCED-PASS + IN-PLACE-MULTIPLY oracle path (EHMulPass.lean +
--   EHMulInPlace.lean): the drop-in replacement for `ehWindowInPlaceReducedAt` with NO `numWin*wM=bits`.
--   [A] `expWindowStepOfAtMul_reducedRow_branch_step` (branch_step specialized at `expTableModNMul`, increment
--   `(g_k^windowV·2^(prefixW mulWidths j)·windowV mulWidths y j)%N`).  [B] the pass fold `expWindowPassOfAtMul`
--   over `j < mulNumWin bits wMmax` + `expWindowPassOfAtMul_decode_branch_sum_acc` + reduced-pass wrapper
--   `ehWindowPassReducedAtMul_decode_branch_sum_acc`.  [C] the RESIDUE COLLAPSE `mulReducedSum_residue`
--   (`(∑_l (C·2^(prefixW mulWidths l)·windowV mulWidths y l)%N)%N = (C·y)%N` via `mulWindowedExpansion` — the
--   hbits-free replacement for `(2^wM)^numWin=2^bits`) + `ehWindowPassReducedAtMul_decode_residue`.  [D] the
--   inverse table/pass `expTableInvModNMul` + `ehWindowInvPassReducedAtMul_roundTrip`.  [E] the in-place gate
--   `ehWindowInPlaceReducedAtMul` (fwd ; accYSwap ; inv) + `ehWindowInPlaceReducedAtMul_per_term` + the CAPSTONE
--   `ehWindowInPlaceReducedAtMul_per_term_residues` (result register ≡ `(g_k^windowV·y)%N`, cleared acc ≡ 0 mod N,
--   via inverse pairing; NO hbits).  The hbits-free analogue of `ehWindowInPlaceReducedAt_per_term_residues`.
#check @FormalRV.Audit.GidneyEkera2021.EHMulPass.expWindowStepOfAtMul_reducedRow_branch_step
#check @FormalRV.Audit.GidneyEkera2021.EHMulPass.mulReducedSum_residue
#check @FormalRV.Audit.GidneyEkera2021.EHMulPass.ehWindowPassReducedAtMul_decode_residue
#check @FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowInvPassReducedAtMul_roundTrip
#check @FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowInPlaceReducedAtMul_per_term
#check @FormalRV.Audit.GidneyEkera2021.EHMulInPlace.ehWindowInPlaceReducedAtMul_per_term_residues
-- ★★★ Round 76 — the ONE-PASS TWO-COSET STATE / off-bad / pmDist stack ported onto the hbits-free gate
--   `ehWindowInPlaceReducedAtMul` (EHMulTwoCoset.lean, 30 #verify_clean; port of Rounds 64-66 with the footprint
--   `expMulInputAccOfV` [numWin*wM y-register] → `expMulInputAccOfVMul` [bits y-register], eBaseDefaultVMul :=
--   1+2*(wEmax+wMmax)+(2*bits+1)+bits).  [A] cosetBandStateTwoAtMul / bandEmbed2AtMul / dataBandStateTwoAtMul +
--   `ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo` (the genuine uc_eval(Gate.toUCom(expTopIdxVMul)
--   (ehWindowInPlaceReducedAtMul))·state action, via uc_eval_toUCom_acts_on_basis + R75 per_term).  [B] off-bad
--   agreement `_onePass_twoCoset_offBad_univ` + `_phys_badMass_univ` (≤ 2·mulNumWin/2^cm) + total-mass eq.  [C] the
--   exp-superposition wrapper + `_pre_qft_DataRelabelAgreeOff_R` + `_pre_qft_{phys,ideal}_badMass_R` + the KEY BAR
--   `ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R` — a pmDist bound ≤ √(4·((∑ₑ‖c e‖²)·(2·mulNumWin/2^cm)))
--   on the ACTUAL new gate's uc_eval state, with NO `hbits : numWin*wM=bits`.
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_phys_badMass_univ
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R
-- ★★★ Round 77 — the hbits-free AtMul FOLD → TWO-BASE → POST-QFT TRANSPORT → group-fibre ≥1/8 SUCCESS capstone
--   (EHMulFoldTwoBase.lean [A/B] + EHMulSuccess.lean [C/D/E]).  This is the Round-70 coherent-QFT ≥1/8−error
--   success theorem with the multiplication-window exactness assumption `numWin*wM=bits` FULLY REMOVED from the
--   entire chain (oracle → fold → two-base → QFT → success).  [A] `ehWindowInPlaceReducedFoldAtMul` (fold of the
--   hbits-free gate over exponent windows) + t-pass telescope `_pmDist_le` (via the Round-76 one-pass bound).  [B]
--   `ehTwoBaseWindowedInPlaceReducedFoldAtMul` + `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`, ideal side
--   `ehModexpGroupTarget g y_inv N x y`.  [C] `ehTwoBaseWindowedInPlaceReducedFoldAtMul_post_qft_pmDist_le` +
--   `adapter_post_qft_pmDist_leAtMul` (survives permState (cosetBandSwapVMul) + colReindex (adapterDim_eqVMul) +
--   flatControlBitReverse + liftedTwoRegQFT).  [D] `adapter_post_qft_group_fibre_good_transferAtMul` (reusing the
--   footprint-generic Born/QFT-marginal/group-fibre engines).  [E] the CAPSTONE
--   `adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul`: physical good prob of the
--   LITERAL hbits-free folded oracle + real bit-reversal adapter + coherent QFT ≥ 1/8 − 2·(nY+nX)·√(4·(2·
--   mulNumWin bits wMmax/2^cm)) under `EHNoWrap S` — error uses `mulNumWin bits wMmax`, NO `hbits`, NO old gate.
#check @FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_pmDist_le
#check @FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le
#check @FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_pmDist_leAtMul
#check @FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_group_fibre_good_transferAtMul
#check @FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul
-- ★★ Round 78 — the from-|0…0⟩ INITIALIZATION weld for the hbits-free AtMul capstone (EHMulInitPrep.lean).
--   STATUS DISTINCTION (per reviewer): PREPARED-INPUT semantic success is CLOSED (Round 77, from
--   `foldIdealStateAtMul … 0`).  from-|0…0⟩ SYNTACTIC init is now PARTIAL:
--     • [A] `foldIdealStateAtMul_zero_eq_kron` — the pass-0 ideal state factors as (two-coset data band) ⊗
--       (uniform exponent superposition).
--     • [B, EXPONENT LEG CLOSED] `expPlacementPrepAtMul` (a REAL `map_qubits (npar_H Le)` circuit) +
--       `expPlacementPrepAtMul_weld` — the exponent register IS prepared from `|0…0⟩` by a genuine uc_eval gate.
--     • [C, DATA LAYOUT = CONCRETE WIRE PERM] `dataWireRouteAtMul` (a CONCRETE `Equiv.Perm (Fin eBaseDefaultVMul)`
--       routing contiguous coset bits → the interleaved augend / bits-wide y-register / control positions) +
--       `dataBandStateTwoAtMul_wire_layout_weld`: the data band = `permState (wireBasisPerm … dataWireRouteAtMul)`
--       of the ordinary CONTIGUOUS two-coset state — a REAL wire-induced basis permutation (via
--       `permState_wireBasisPerm_f_to_vec`), NOT `Fintype.equivOfCardEq`/`extendSubtype`.  (This is the fix the
--       old `dataLayoutPerm` lacked.)
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.foldIdealStateAtMul_zero_eq_kron
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.expPlacementPrepAtMul_weld
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataBandStateTwoAtMul_wire_layout_weld
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_wireLayoutInput
-- ★★ Round 79 — the DATA-band wire layout is now a REAL SWAP-NETWORK `uc_eval` GATE (Deliverable A+B).
--   The Round-78 permGate blocker (`permGate_wellTyped` needs `reg.length ≤ anc.length + 1`, false on the tight
--   ancilla-free `eBaseDefaultVMul` band) is RESOLVED the way the reviewer suggested — a bounded-width SWAP
--   network, which needs NO ancilla.  Deliverable A: `WirePermSwapNetwork.wirePermSwapGate` — a GENERIC, reusable
--   `Equiv.Perm (Fin dim) → Gate` realized as a real swap network (predicate `SwapNet`: only `Gate.I`/`swapPair`/
--   `Gate.seq`; no `permGate`, no `equivOfCardEq`), with `wirePermSwapGate_uc_eval`: `uc_eval (toUCom dim
--   (wirePermSwapGate dim π)) · s = permState (wireBasisPerm dim π).symm s` for ALL states s (via
--   `Equiv.Perm.swap_induction_on` + `gateToPerm = wireBasisPerm`).  Deliverable B: `dataWireRouteGateAtMul` :=
--   that gate at `π = dataWireRouteAtMul`, with `dataBandStateTwoAtMul_wire_layout_uc_eval`: the DATA band
--   `dataBandStateTwoAtMul … 0 1 0 id = uc_eval (toUCom … dataWireRouteGateAtMul) · contigTwoCosetUniformStateAtMul`
--   — a real `uc_eval` gate REPLACING the Round-78 `permState (wireBasisPerm …)` data placement.
#check @FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork.wirePermSwapGate_uc_eval
#check @FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork.wirePermSwapGate_uc_eval_f_to_vec
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataBandStateTwoAtMul_wire_layout_uc_eval
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataWireRouteGateAtMul_correct_branch
-- ★★ Round 79 Deliverable C (source FACTORIZATION) — the contiguous two-coset SOURCE is a CLEAN TENSOR of two
--   single-coset factors plus clean rest.  `contigFunAtMul_factor`: the source funbool factors, on the split
--   register `1+(bits+(bits+restDim))`, as control|1⟩ ⊗ (`va` LSB block) ⊗ (`vy` LSB block) ⊗ |0…0⟩_rest.
--   `contigTwoCosetUniformStateAtMul_split_factor`: summing the two coset windows through the (bilinear) tensor,
--   the whole source = `|1⟩ ⊗ cosetWindowLSBState(0) ⊗ cosetWindowLSBState(1) ⊗ |0…0⟩`, where each
--   `cosetWindowLSBState bits N cm k` is an ORDINARY single-coset uniform state in LSB layout on `bits` wires —
--   the object one `RunwayPrepCore.cosetStatePrep` prepares ONLY VIA the R80 scaling + clean-ancilla +
--   bit-reversal bridge (`cosetStatePrep` alone gives a SCALED value-indexed state on `2·bits` wires).  This is
--   the reviewer's C fallback: the source is
--   factored into two contiguous coset factors + clean rest, isolating the remaining prep to two INDEPENDENT
--   single-coset preps + a control NOT.
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.contigFunAtMul_factor
#check @FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.contigTwoCosetUniformStateAtMul_split_factor
-- ★ from-|0…0⟩ DATA LEG still PARTIAL after R79: exponent leg (real npar_H circuit) + data-LAYOUT gate (real
--   SWAP network) + source FACTORIZATION (two coset factors + clean rest) are all DONE.  REMAINING (D/E): the
--   full `cosetStatePrep`×2 WELD — matching `cosetState`'s Nat-value index / ancilla / `2^bits` scaling to the
--   LSB-layout `cosetWindowLSBState` and placing the two factors at wire offsets `1` and `1+bits` — then
--   threading `contigTwoCosetPrep ; dataWireRouteGateAtMul ; expPlacementPrepAtMul` into ONE full-register
--   `uc_eval initGate · basis0` (Deliverable D), and re-basing the `…_from_wireLayoutInput` capstone onto it
--   (Deliverable E).  The `…_from_wireLayoutInput` capstone still takes the contiguous source as a SEMANTIC
--   input; its data placement is now a real circuit (`dataBandStateTwoAtMul_wire_layout_uc_eval`) and the source
--   is now a proven two-coset tensor, but the capstone has NOT been re-based onto the full `uc_eval initGate`.
--   So the FULL from-|0…0⟩ syntactic init is NOT closed — layout gate + source factorization are real; the
--   cosetStatePrep weld (D) and full-gate capstone (E) remain.
-- ★★ Round 80 Deliverable A (SINGLE-COSET scaling / ancilla / bit-order BRIDGE, EHMulScratchPrep.lean) — closes
--   the R79 "cosetStatePrep does not directly produce cosetWindowLSBState" gap HONESTLY, with EXPLICIT scratch
--   (no dropped ancillas, no same-dimension claim).  [A1] `cosetState_scale_factor` /
--   `uc_eval_cosetStatePrep_factor`: `uc_eval (cosetStatePrep cm rest N k …) · basis0 (prepDim) = QState.cast
--   (kron_vec (cosetState (2^(cm+rest)) N cm k) (basis0 (cm+rest)))` — the SCALED full-register coset state
--   `cosetStatePrep` produces factors as (value coset state on the TOP cm+rest wires) ⊗ (clean prep ancilla on
--   the LOW cm+rest wires); the ancilla is an EXPLICIT `basis0` tensor factor, and the `prepDim = 2·(cm+rest)`
--   register-shape is a documented `QState.cast` (pure Nat associativity, `prepDim cm rest ≠ (cm+rest)+(cm+rest)`
--   defeq).  [A2] `bitRev_branch` / `permState_bitRev_cosetState` / `uc_eval_bitRevGate_cosetState`: the minimal
--   BIT-ORDER adapter — `cosetState`'s MSB-first VALUE indexing vs R79 `cosetWindowLSBState`'s LSB `f_to_vec`
--   layout differ by the `bitReverseVal` wire permutation `bitRevPerm`, realized as a REAL SWAP network
--   (`WirePermSwapNetwork.wirePermSwapGate bits _ (bitRevPerm bits)`, no permGate); its `uc_eval` action turns
--   the value-form coset state into the LSB-form `cosetWindowLSBState`.
#check @FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.uc_eval_cosetStatePrep_factor
#check @FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.uc_eval_bitRevGate_cosetState
-- ★ REMAINING after R80-A / R81: build the two-coset contiguous-source prep with EXPLICIT scratch (control X +
--   two single-coset preps at wire offsets `1` and `1+bits` + clean rest), then thread with `dataWireRouteGate
--   AtMul` + `expPlacementPrepAtMul` into ONE `uc_eval initGateWithScratch · basis0`, then rebase the R77/R79
--   capstone (`…_from_zero_with_prepScratch`) using the R81 clean-scratch prob lift.
-- ★★ Round 82 Deliverable A (DONE) — the SINGLE-COSET LSB prep as a REAL circuit with EXPLICIT scratch
--   (EHMulFromZeroInit.lean).  `singleCosetLSBPrepWithScratch cm rest N k … := cosetStatePrep ; (bit-reversal
--   on the value half)`, a genuine `BaseUCom (prepDim cm rest)`; `uc_eval_singleCosetLSBPrepWithScratch`:
--   `uc_eval singleCosetLSBPrepWithScratch · basis0 (prepDim cm rest) = colReindex (kron_vec (cosetWindowLSBState
--   (cm+rest) N cm k) (basis0 (cm+rest)))` — value half = LSB coset state, ancilla half = EXPLICIT clean prep
--   scratch (NOT dropped); `prepDim = 2·(cm+rest)` register-shape is an honest `colReindex` (= `QState.cast`).
--   This CLOSES the R81 "uc_eval-under-dimension-cast" plumbing: composes R80 `uc_eval_cosetStatePrep_factor` +
--   `uc_eval_bitRevGate_cosetState` via `CosetFactoringCircuitPrepared.uc_eval_dimcast_mul`/`colReindex_cast` +
--   `SQIRPort.uc_eval_control_register_circuit_kron_vec` (bit-reversal acts on the LEFT/value factor).
#check @FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit.uc_eval_singleCosetLSBPrepWithScratch
-- ★★ Round 83 (two-coset prep, REORDER-SWAP core — EHMulTwoCosetPrep.lean): the mathematical core of
--   `contigTwoCosetPrepWithScratch`.  Two `singleCosetLSBPrepWithScratch` placed contiguously (value+scratch
--   per coset) + control-`X` give the INTERLEAVED state `|1⟩⊗(v0⊗s0)⊗(v1⊗s1)⊗|0…0⟩rest` (=`interleavedSumState`,
--   summed over the two coset windows).  `reorderGateTwoCoset` — a REAL SWAP network (`wirePermSwapGate` of the
--   concrete piecewise-affine `reorderPerm`, no `permGate`) — pulls the two prep-scratch blocks to the RIGHTMOST
--   factor.  `uc_eval_reorderGate_interleaved`: `uc_eval reorderGateTwoCoset · interleavedSumState = kron_vec
--   (|1⟩ ⊗ cosetWindowLSBState(0) ⊗ cosetWindowLSBState(1) ⊗ |0…0⟩rest) (basis0 (2·bits))` — i.e. (contiguous
--   two-coset SOURCE) ⊗ (clean 2·bits scratch), CONSUMING `contigTwoCosetUniformStateAtMul_split_factor`.
--   Proof: per-wire weld `interleavedFun_reorder_eq_contigFun` → per-branch `interleaved_branch_reorder`
--   (`permState_wireBasisPerm_f_to_vec`) → summed reorder `reorder_interleaved_sum` (f_to_vec scratch split +
--   bilinear scratch pull + split_factor).  REMAINING for full B: the PLACEMENT plumbing (two
--   `singleCosetLSBPrepWithScratch` embeddings + control-`X` → `interleavedSumState`), then compose C/D.
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.uc_eval_reorderGate_interleaved
-- ★★ Round 84 (placement plumbing, DELIVERABLE-A HELPER — EHMulTwoCosetPlacement.lean): the CLEAN single-coset
--   prep, `colReindex` absorbed once.  `singleCosetLSBPrepClean := prepDim_eq ▸ singleCosetLSBPrepWithScratch :
--   BaseUCom ((cm+rest)+(cm+rest))`; `uc_eval_singleCosetLSBPrepClean`: `uc_eval singleCosetLSBPrepClean · basis0
--   ((cm+rest)+(cm+rest)) = kron_vec (cosetWindowLSBState (cm+rest) N cm k) (basis0 (cm+rest))` — a PLAIN kron,
--   NO residual `colReindex` (absorbed via `uc_eval_dimcast_mul` + `colReindex_basis0` + `colReindex_colReindex_
--   symm`).  This is the reviewer's Deliverable-A helper and the clean building block for the placement.
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_singleCosetLSBPrepClean
-- ★★ Round 85 (placement FOUNDATIONS, EHMulTwoCosetPlacement.lean) — every enabling lemma for the placement is
--   now proved kernel-clean; the placement theorem itself is NOT yet assembled.  DONE: `wellTyped_dimcast`
--   (WellTyped transports along a register-dim cast, `subst`); `cosetStatePrep_wellTyped` /
--   `singleCosetLSBPrepWithScratch_wellTyped` / `singleCosetLSBPrepClean_wellTyped` (the full WellTyped chain for
--   the embedded preps, assembled from `npar_H_well_typed` + `wellTyped_toUCom_of_Gate_WellTyped` +
--   `cosetStatePrep_permGate_wellTyped` + `wellTyped_map_qubits_id_embed`); `basis0_split`
--   (`basis0 (a+b) = kron_vec (basis0 a) (basis0 b)`, via `kron_vec_of_basis_combine`); `uc_eval_ctrlX_basis0`
--   (`uc_eval (toUCom 1 (Gate.X 0)) · basis0 1 = f_to_vec 1 (fun _=>true)`, via `uc_eval_toUCom_acts_on_basis`).
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.singleCosetLSBPrepClean_wellTyped
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_ctrlX_basis0
-- ★★★ Round 86 (placement + FULL from-|0…0⟩ two-coset prep, EHMulTwoCosetPlacement.lean) — the R85 foundations
--   are now ASSEMBLED into the placement theorem and the full prep.  Three headlines, all `#verify_clean`:
--   [B] `uc_eval_twoCosetInterleavedPrep` — the REAL circuit `twoCosetInterleavedPrep` (control-`X` ;
--     `singleCosetLSBPrepClean(0)` on `[1,1+(bits+bits))` via map_qubits (1+·)∘id ; `singleCosetLSBPrepClean(1)`
--     on the next block via map_qubits (1+·)∘((bits+bits)+·)∘id) carries `|0…0⟩` to the NATURAL nested-kron
--     `|1⟩ ⊗ (cw0 ⊗ s0) ⊗ (cw1 ⊗ s1) ⊗ |0…0⟩_rest` at dim `1+((bits+bits)+((bits+bits)+restDim))`.
--   [C] `uc_eval_twoCosetInterleavedPrepTC` (THE REVIEWER'S MINIMUM BAR) — the SAME circuit cast ONCE onto the
--     `totalTC` register: `uc_eval twoCosetInterleavedPrepTC · basis0 (totalTC) = interleavedSumState` VERBATIM.
--     The edge `colReindex` distributes through the coset-window double sum (`colReindex_sum`/`_smul`) onto each
--     `interleavedFun` branch (`interleaved_branch_natural` welds the natural nested-kron = `f_to_vec interleavedFun`;
--     `colReindex_f_to_vec` recasts the dim-form).
--   [D] `uc_eval_contigTwoCosetPrepWithScratch` — the FULL prep `contigTwoCosetPrepWithScratch` (interleaved prep ;
--     `reorderGateTwoCoset`, no cast) carries `|0…0⟩` to `(|1⟩ ⊗ cw0 ⊗ cw1 ⊗ |0…0⟩_rest) ⊗ (clean 2·(cm+rest)
--     scratch)`, composing [C] with the R83 reorder core `uc_eval_reorderGate_interleaved`.  The from-|0…0⟩
--     two-coset contiguous-source prep with EXPLICIT scratch is now CLOSED as a real `uc_eval` circuit.
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_twoCosetInterleavedPrep
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_twoCosetInterleavedPrepTC
#check @FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_contigTwoCosetPrepWithScratch
-- ★★ Round 87 (SOURCE-STATE EQUALITY of the two files, EHMulFromZeroCapstone.lean) — the R86 prep and the R77
--   capstone were only KNOWN (in the reader's head) to prepare the same two-coset source; R86 emits it on register
--   `1+(bits+(bits+restDim))`, the capstone (`ehTwoBaseAtMulInitState`) consumes it on `eBaseDefaultVMul`.  This
--   round DISCHARGES that gap with a genuine state+dim weld (the crux the file headers flagged OPEN).  All
--   `#verify_clean`:
--   [crux] `contigSum_width_recast` — the split-factor coset sum at width `1+(bits+(bits+restDim))`, transported by
--     ONE register cast `colReindex hdim`, IS `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm` at width
--     `eBaseDefaultVMul`.  `contigFunAtMul` is width-agnostic ⇒ the cast passes through ∑/•/f_to_vec (R86
--     `colReindex_{sum,smul,f_to_vec}`); restDim forced = `1+2·(wEmax+wMmax)+bits`.
--   [consumes] `sourceBand_recast` (R86 source band ⊗-cast = capstone source), `colReindex_kron_left` (recast the
--     LEFT/core factor of a kron, scratch untouched), `contigTwoCosetPrepWithScratch_source_recast` (the R86 prep
--     CIRCUIT, cast, IS `contigTwoCosetUniformStateAtMul ⊗ (clean 2·(cm+rest) scratch)`).  The two files now
--     provably compose at the SOURCE level.
#check @FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.contigSum_width_recast
#check @FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.contigTwoCosetPrepWithScratch_source_recast
-- ★★★ Round 88 (FROM-|0…0⟩ INIT GATE + WELD, EHMulFromZeroCapstone.lean) — Deliverable A/B CLOSED.  The full
--   scratch-extended initialization is now a REAL `uc_eval` circuit from `|0…0⟩`, and the init-state weld is
--   proved in the EXACT clean target form (no cast/colReindex residue on either side).  `#verify_clean`:
--   • `ehTwoBaseAtMulInitGateWithScratch` — `UCom.seq` of THREE real stages at `fullDim = (eBaseDefaultVMul+Le)
--     +2·(cm+rest)`: (1) `dataScratchPrepRecast` (R86 two-coset prep transported to footprint width, its own
--     `uc_eval·|0…0⟩ = contigTwoCosetUniformStateAtMul ⊗ scratch` via the R87 source recast); (2) the data-band
--     wire-routing SWAP network `dataWireRouteGateAtMul`; (3) `expPlacementPrepAtMul`.
--   • `uc_eval_ehTwoBaseAtMulInitGateWithScratch` — `uc_eval (initGate) · basis0 fullDim = kron_vec
--     (ehTwoBaseAtMulInitState wEmax wMmax (cm+rest) N cm wY wX nX nY) (basis0 (2·(cm+rest)))`.  Proof: seq-peel;
--     stage1 (dimcast + control_register + `uc_eval_dataScratchPrepRecast`); the "no-swap" MERGE (the prep-scratch
--     and exp-region are BOTH `|0…0⟩`, so re-associate the one clean block — `colReindex_kron_vec_assoc` +
--     `basis0_split` + `Nat.add_comm`); stage2 folds the SWAP net onto `contigSource→routedData`; stage3 folds
--     `routedData ⊗ basis0 Le` and closes by `rfl` (that first factor IS `ehTwoBaseAtMulInitState` by def).  New
--     WellTyped chain built (`reorderGateTwoCoset_wellTyped` … `dataScratchPrepRecast_wellTyped`).
#check @FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.uc_eval_ehTwoBaseAtMulInitGateWithScratch
-- ★★★ Round 88 ALSO CLOSES the from-|0…0⟩ PHYSICAL SUCCESS CAPSTONE (Deliverable C/D, EHMulFromZeroCapstone.lean).
--   All `#verify_clean` (independently re-verified: 19 ACCEPTS, 0 REJECTS, statement audited non-vacuous + exact
--   parent bound).
--   (C) `liftPermLowFix σ s` — the scratch-fixing lift of ANY core basis-perm (σ on the high `n` bits, id on the
--     low `s`), a genuine `Equiv.Perm` via `kron_vec_combine`/`_high`/`_low`.  `permState_liftPermLowFix_kron`:
--     `permState (liftPermLowFix σ s) (kron_vec A B) = kron_vec (permState σ A) B` (GENERAL in B, entrywise via
--     `kron_vec_apply_combine`).  `permState_cosetBandSwap_kron_basis0` = the `cosetBandSwapVMul` case onto `basis0`.
--   (D) `…_partialWindowAtMul_from_zero_with_prepScratch` — SAME `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` bound
--     under `EHNoWrap S` as `…_from_wireLayoutInput`, but the physical input is LITERALLY `uc_eval
--     (ehTwoBaseAtMulInitGateWithScratch …) · basis0 fullDim`, EVERY pipeline stage (oracle ; bit-reversal ; QFT
--     via `map_qubits id`+control_register ; `permState cosetBandSwapVMul` via the C lift ; adapterDim `colReindex`
--     via `colReindex_kron_left`) lifted over the `2·(cm+rest)` scratch, which is then stripped by
--     `prob_partial_meas_kron_basis0`.  ★ The from-|0…0⟩ coherent-QFT ≥1/8−error success of the EH partial-window
--     oracle with EXPLICIT prep scratch is CLOSED.
#check @FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.permState_cosetBandSwap_kron_basis0
#check @FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_zero_with_prepScratch
-- ★ REMAINING (out of scope, genuinely open): concrete `EHNoWrap` witness; semi-classical / recycled QFT;
--   same-object resource counting.
-- ★ TOOL STATUS (R81): the LOW-WIRE / left-factor gate-embedding lemma already EXISTS —
--   `FormalRV.QPE.PhaseKickback.uc_eval_control_register_circuit_kron_vec` (c : BaseUCom m) (χ ψ):
--   `uc_eval (map_qubits id c : BaseUCom (m+anc)) · kron_vec χ ψ = kron_vec (uc_eval c · χ) ψ` (acts on the LEFT
--   factor); the RIGHT-factor dual is `TwoRegisterQFT.uc_eval_map_qubits_shift_kron_vec`.  ★REMAINING OBSTACLE:
--   composing `cosetStatePrep` (BaseUCom `prepDim = cm+(cm+2·rest)`) with the value-wire bit-reversal via these
--   embeddings requires reconciling the `prepDim ≠ (cm+rest)+(cm+rest)` register-shape (the `QState.cast` in
--   `uc_eval_cosetStatePrep_factor`) with `uc_eval`, i.e. a `uc_eval`-under-dimension-`cast` naturality step — a
--   real multi-piece construction, not yet done.  So from-zero init is NOT yet closed; the single-coset prep
--   bridge (R80) + the clean-scratch prob lift (R81-C) are.
-- ★★ Round 81 Deliverable C (DONE) — the clean-scratch measured-probability lift, HONESTLY.  Reviewer P1: the
--   lift is NOT `SQIRPort.prob_partial_meas_basis_kron_vec` (that measures the WHOLE left factor of a `kron_vec
--   a b`), whereas the capstone measures a CONTROL SUB-REGISTER of the core with prep scratch appended.  The
--   correct lemma `EHMulScratchPrep.prob_partial_meas_kron_basis0` (m d anc y) (hmd : m ≤ d) (hy : y < 2^m):
--   `prob_partial_meas (basis_vector (2^m) y) (kron_vec Ψ (basis0 anc)) = prob_partial_meas (basis_vector (2^m)
--   y) Ψ` — measured `m`-qubit register a SUB-register of the `d`-qubit core `Ψ`, clean `anc`-qubit prep scratch
--   appended on the RIGHT.  Proved from `prob_partial_meas_basis_vector`'s definition by reindexing the rest-sum
--   over `Fin(2^(d-m)) × Fin(2^anc)` (`kron_vec_combine`); the scratch (`2^anc`) sum collapses to `1`
--   (`basis0_normSq_sum`).  This is the tool that lets the from-|0…0⟩ capstone ignore the two `cosetStatePrep`
--   scratch registers.
#check @FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.prob_partial_meas_kron_basis0
-- ★ SUPERSEDED: the Round-70 `EHTwoBaseFoldSuccessAt.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_
--   partialWindow` capstone (which runs through the OLD At oracle and carries the multiplication-window exactness
--   `numWin*wM=bits` implicitly via `eBaseDefaultV … numWin`) is now SUPERSEDED by the AtMul capstone above, which
--   removes that assumption.  The old capstone remains verified/kept as the fixed-mul-tiling special case.
--   REMAINING (genuinely separate blockers, per the reviewer): the from-|0⟩ syntactic data-prep gate (a routing/
--   construction gap); concrete `EHNoWrap` discharge for RSA instances; the semi-classical/recycled QFT variant
--   (paper-resource fidelity); then same-object third-party resource counting.  Coherent QFT only; no resource counting.
--   Also still open: the from-|0⟩ SYNTACTIC state-prep gate at the partial-window widths (the exponent
--   leg is a real npar_H circuit; the DATA-coset leg still needs a proved wire-permutation prep gate — see the
--   fixed-width `EHTwoBaseFoldSuccess` layout weld), and the semi-classical/recycled QFT resource variant.
--   (4) SAME-OBJECT RESOURCE weld (no resource counting until correct through QFT/success).
--   (5) the semi-classical/recycling QFT variant vs. the coherent control QFT used here.
-- ★★★ Round 89 — the GE2021-FACING PACKAGING of the Round-88 from-|0…0⟩ physical success capstone
--   (EHMulConcreteCapstone.lean, `#verify_clean` ACCEPTS).  `ehMul_from_zero_prepScratch_success_concrete`
--   restates the Round-88 conclusion VERBATIM (same `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` bound on the
--   LITERAL syntactic init `ehTwoBaseAtMulInitGateWithScratch` ; oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMul`
--   ; `permState (liftPermLowFix (cosetBandSwapVMul …))` ; adapterDim `colReindex` ; control bit-reversal
--   `flatControlBitReverse` ; coherent two-register QFT `liftedTwoRegQFT` — all lifted over the `2·(cm+rest)`
--   prep scratch), but at the CANONICAL GE2021 exponent schedule (`wX = widthsOf (ℓ+m) wEmax`,
--   `wY = widthsOf ℓ wEmax`, `nX = numWindows (ℓ+m) wEmax`, `nY = numWindows ℓ wEmax`,
--   `restDim = 1+2·(wEmax+wMmax)+(cm+rest)`).  The assumptions are REDUCED to: (a) the packaged mechanical
--   bundle `EHMulConcreteSideConditions` (positivity, the two modular-inverse relations, register-budget fits,
--   footprint-width match) — NO analytic content; PLUS (b) the SINGLE analytic order-size assumption
--   `EHNoWrap S := 2^(ℓ+m)+2^ℓ·d ≤ S.r` (a lower bound on the multiplicative order `r`), which is NOT a
--   circuit-semantics gap and NOT derivable from `EHWeldSetting` — witnessed theorem-shaped by
--   `ge2021_rsa_no_wrap_incompatible` (FALSE for the old `ℓ=m` RSA specialization; GE2021 makes it satisfiable
--   via `ℓ = m−20`).  The `≥1/8` core follows from `EHNoWrap` ALONE (`GroupDominatesEhProb_of_noWrap`, clean).
--   This is PACKAGING (no new oracle machinery, no resource counting, no abstract prepared-state wrapper).
--   From-|0…0⟩ coherent-QFT SEMANTIC correctness is CLOSED modulo (a) the bundle and (b) `EHNoWrap`.
#check @FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone.ehMul_from_zero_prepScratch_success_concrete
-- ★ EXPLICITLY STILL OPEN (out of scope of this packaging): concrete `EHNoWrap` / order-size discharge for RSA
--   instances (a number-theoretic fact about `r`, not a circuit obligation); the semi-classical / recycled-QFT
--   variant (paper-resource fidelity); same-object resource counting through QFT/success; the physical / QEC layer.

-- ★★★ Round 91 — the AUDIT-HARDENED CHAINED END-TO-END assembly + the VACUITY CHECK
--   (EkeraHastadEndToEnd.lean, all `#verify_clean` ACCEPT).
--   [A — VACUITY CHECK, NEW] `ge2021_success_bound_positive`: the from-|0…0⟩ capstone's `≥ 1/8 − error`
--     bound is `≥ 1/16 > 0` whenever the coset pad `8192·(nY+nX)²·mulNumWin ≤ 2^cm` holds; `cmPad` is an
--     EXPLICIT realizing pad (`Nat.clog`).  This closes the "the bound may be negative/vacuous" risk.
--   [B1 — POSITIVITY OF THE REAL CIRCUIT, NEW] `ge2021_circuit_success_prob_positive`: the LITERAL from-
--     |0…0⟩ circuit's good-control probability is `≥ 1/16 > 0` (composition of the capstone with [A]).
--   [B2 — CHAINED END-TO-END, NEW, CONDITIONAL] `ge2021_end_to_end_circuit_recovers_factors`: a SINGLE fused
--     inequality `1/16 ≤ ∑_{x ∈ goodPairControls | latticePostProcess x recovers 2a+1,2b+1} prob_partial_meas(circuit,x)`.
--     The probability attaches to the RECOVERY EVENT (index set = recovery-success subset of the measured good
--     outcomes); its writable substantive core is the `theorem ge2021_recoverySet_eq_goodControls`.
--     ⚠️⚠️ `hrecover : ∀ x ∈ goodPairControls, latticePostProcess x = S.d` is an IDEALIZATION strictly STRONGER
--     than Ekerå Lemma 1/2, and UNDISCHARGED — read B2 as CONDITIONAL, not "measurement recovers the factors":
--       (i)  CERTAIN vs PROBABILISTIC (recovery on EVERY good outcome vs a lattice-good SUBSET);
--       (ii) makes the predicate TOTAL, so B2 reduces EXACTLY to B1 — NO extra probabilistic content;
--       (iii) EXISTENCE vs EFFICIENCY: satisfiable by `fun _ => S.d` (returns the KNOWN answer), NOT an
--             efficient lattice/CVP algorithm from the measurement data (the paper's actual claim).
--     A faithful Lemma 1/2 needs LLL/CVP theory absent from Mathlib.  The GENUINE new results are A + B1.
--   [NON-VACUITY, NEW] `weldWitnessRSA` + `weldWitnessRSA_endToEnd`: a CONCRETE DISTINCT-PRIME RSA witness
--     (`N = 143 = 11·13`, `a=6 ≠ b=5`, `g=2` of order `60`, `ℓ=1, m=4, d=11`, window `54 ≤ 60`) at which
--     B2 is INHABITED (with `latticePostProcess := fun _ => 11`, the KNOWN DL) — disproving that
--     `EHNoWrap ∧ RSA-structure` is vacuous, at two DISTINCT primes.  (Cryptographic-scale `EHNoWrap` for
--     large RSA + a faithful efficient Lemma 1/2 remain the open, Mathlib-blocked steps.)
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_success_bound_positive
#print axioms FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_success_bound_positive
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_circuit_success_prob_positive
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_recoverySet_eq_goodControls
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_end_to_end_circuit_recovers_factors
#print axioms FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_end_to_end_circuit_recovers_factors
#print axioms FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.weldWitnessRSA_endToEnd

-- ★★★ Round 92 — SAME-OBJECT T/TOFFOLI COUNT on the LITERAL EH modexp oracle (EHOracleTCount.lean, NEW).
--   Attacks a paper-headline figure that previously rode NO semantic theorem: the EXACT `Gate`
--   `ehTwoBaseWindowedInPlaceReducedFoldAtMul` used by the success capstone (`EHMulConcreteCapstone:136`)
--   had no T-count anywhere.  Counted with the SHARED `Gate.tcount` / `toffoliCount = tcount/7` by fold
--   induction composing the leaf counts (`tcount_lookupAddAtOf` = 2 QROM reads + Cuccaro,
--   `tcount_copyWindowAt`/`tcount_accYSwap` = 0, `tcount_cuccaro_n_bit_adder_full` = 14·bits) — no private
--   counter, no `WindowedCostModel.toffoliCount` (ℚ).
--   HEADLINE `ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount`:
--     tcount = (nY+nX)·2·mulNumWin bits wMmax·(28·(wEmax+wMmax)·2^(wEmax+wMmax) + 14·bits).
--   SAME-OBJECT WELD `eh_oracle_sameObject_weld`: (count) ∧ (the pre-existing `pmDist` semantic bound) on
--   the IDENTICAL term.  CONCRETE at the N=143 witness (wEmax=5,wMmax=1,bits=28): 1 248 128 T = 178 304 Toffoli.
--   ⚠️ T/Toffoli on the ORACLE Gate ONLY — no qubit claim; the circuit runs at the COHERENT-QFT width
--   (`:106-109`); the paper's 3n-qubit / stacked-modexp headline is CONDITIONAL on the unformalized
--   semi-classical QFT and is NOT claimed here.
#check @FormalRV.Audit.GidneyEkera2021.EHOracleTCount.ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount
#print axioms FormalRV.Audit.GidneyEkera2021.EHOracleTCount.ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount
#check @FormalRV.Audit.GidneyEkera2021.EHOracleTCount.ehTwoBaseWindowedInPlaceReducedFoldAtMul_toffoliCount
#check @FormalRV.Audit.GidneyEkera2021.EHOracleTCount.eh_oracle_sameObject_weld
#check @FormalRV.Audit.GidneyEkera2021.EHOracleTCount.eh_oracle_tcount_witness
#print axioms FormalRV.Audit.GidneyEkera2021.EHOracleTCount.eh_oracle_tcount_witness

-- ★★★ Round 93 — D1 of the SEMI-CLASSICAL / RECYCLED QFT (SemiClassicalQFT.lean, NEW; the qubit-count
--   linchpin).  The success chain runs the COHERENT `liftedTwoRegQFT` on the full `(a+b)`-qubit exponent
--   register; GE2021 RECYCLES it to ONE control qubit + measure-and-classically-controlled rotations.
--   D1 (DONE): `scCPhase ctrl tgt θ = Com.meas ctrl (embedU (Rz θ tgt)) cskip` — the semi-classical
--     replacement for coherent `controlled_Rz`, REAL measurement (`scCPhase_c_eval` shows the projectors
--     are applied — not a no-op); `recycledIterMeas : BaseCom (1 + t)` reuses ONE control qubit (well-typed);
--     `recycled_width_lt_coherent : 1 + t < (a + b) + t` for `2 ≤ a + b` — GENUINELY fewer qubits than the
--     coherent QFT.  All-width, kernel-clean, no fiat equivalence.
-- ★★★ Round 94 — D2-CORE PROVEN (the measurement-deferral is NOT blocked — a diagonal gate commutes with
--   Z-measuring its control).  `semiClassical_measurement_deferral`:
--     `c_eval (scCPhase ctrl tgt θ) = c_eval (embedU (controlled_Rz ctrl tgt θ) ; measure ctrl)`
--   with the SPECIFIC `controlled_Rz` witness, proven from its diagonality (`controlled_Rz_acts_on_basis_correct`:
--   phase e^{iθ} iff ctrl∧tgt) + the phase-gate `Rz` convention (`f_to_vec_Rz_uc_eval`: diag(1,e^{iθ})) — NO
--   global phase, NO `coherent = semiclassical` hypothesis, NO fiat identification.  Density-level (`c_eval`,
--   real projectors).
-- ★★★ Round 95 — (i) LADDER-LIFT DISCHARGED (`ladderLift_deferral`), correcting a FALSE Round-94 obligation.
--   The Round-94 Prop `SemiClassicalQFT_obl_ladderLift` (fold of `scCPhase` = fold of `controlled_Rz` ; measure)
--   was FALSE at the empty fold (`SC [] = id`, but `CO [] ; measure = measure ≠ id`).  Corrected TRUE statement
--   finalizes BOTH sides with the control measurement (outcome-distribution equality) and is PROVEN by induction:
--     `c_eval (SC stages ; measure ctrl) = c_eval (CO stages ; measure ctrl)`
--   composing `semiClassical_measurement_deferral` (D2-core, per gate) + `measure_idem` (measure-and-forget is
--   idempotent) + `crz_measure_comm` (controlled_Rz commutes with measuring its control — from `measure_then_controlled_Rz`,
--   the swapped diagonal deferral).  No fiat, no `hequiv`.  REMAINING (stated as prose, NOT vacuous Props): (ii)
--   QFT-angle instantiation — the coherent `inverse_qft_phase_ladder` is the transpose fold (one target, many
--   controls), needing the multi-control variant; (iii) recycled Born distribution = coherent
--   `liftedTwoRegQFT.prob_partial_meas`; (iv) ≥1/16 success-transfer (gated on (iii)).  Width payoff does NOT
--   transfer success yet.
#check @FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase_c_eval
#check @FormalRV.QFT.SemiClassical.SemiClassicalQFT.semiClassical_measurement_deferral
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalQFT.semiClassical_measurement_deferral
#check @FormalRV.QFT.SemiClassical.SemiClassicalQFT.recycled_width_lt_coherent
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalQFT.recycled_width_lt_coherent
#check @FormalRV.QFT.SemiClassical.SemiClassicalQFT.measure_then_controlled_Rz
#check @FormalRV.QFT.SemiClassical.SemiClassicalQFT.ladderLift_deferral
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalQFT.ladderLift_deferral
-- ★★★ Round 96 — (ii) COHERENT-SIDE regrouping enablers DISCHARGED on the REAL QFT object at the REAL angles
--   (shared QFT layer `FormalRV/QFT/ControlledRzCommute.lean`, kernel-clean):
--     `controlled_Rz_comm` — any two controlled_Rz COMMUTE (diagonality; NO wire-disjointness — covers the
--       QFT-by-control case of a shared target with different controls);
--     `crz_fold_comm_head` — one controlled_Rz commutes past an identity-seeded controlled_Rz fold (empty
--       fold = identity, so the base case is a true triviality — the R94 false-at-empty lesson applied);
--     `inverse_qft_phase_ladder_uc_eval_fold` — the REAL `inverse_qft_phase_ladder n target` at the REAL
--       angles `-(π/2^(j-target))` = `uc_eval (H target) * (controlled_Rz fold over j = target+1 … n-1)`.
--   HONEST GAP (prose, NOT collapsed): COHERENT — (COH-1) cross-ladder by-control regroup (cannot move a
--   controlled_Rz past the non-diagonal H gates of OTHER ladders), (COH-2) bit_reversal_swaps, (COH-3)
--   two-register liftedTwoRegQFT, (COH-4) multi-control ladderLift variant + reset (only a shape-match to
--   `ladderLift_deferral`, not a reduction).  DENSITY — (iii) recycled Born = coherent prob_partial_meas +
--   reset-recycle composition; (iv) ≥1/16 transfer (gated on iii).  NO distribution/success claim made.
#check @FormalRV.QFT.ControlledRzCommute.controlled_Rz_comm
#check @FormalRV.QFT.ControlledRzCommute.crz_fold_comm_head
#check @FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold
#print axioms FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold
-- ★★★ Round 97 — DEN-iii (density Griffiths–Niu distribution equality) COHERENT ENDPOINT DISCHARGED, not an
--   enabler.  `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal` (kernel-clean): the REAL coherent
--     `prob_partial_meas (basis_vector m_dim s) (uc_eval C · ψ)`
--       = ∑ y, (c_eval (Com.embedU C) (ψ·ψ†)) (partial_meas_index …) (partial_meas_index …) |>.re
--   i.e. the coherent Born quantity (DEN-iii's RHS) re-expressed as the DIAGONAL slice-sum of the density
--   matrix (DEN-iii's LHS shape) — the state→density embedding (pure-state ψψ†, Born=diagonal, evolution-embed)
--   in operational form, on the REAL prob_partial_meas / REAL uc_eval / REAL c_eval+embedU.  Non-vacuous at
--   every edge (2^dim/m_dim ≥ 1, never empty — the R94 false-at-empty lesson checked).  This is ONE endpoint
--   of DEN-iii, directly consumed by it, NOT a commutation/fold enabler.
--   STILL OPEN (precise obstacle, prose): the recycled-endpoint read (measure-forget preserves the diagonal —
--   TRUE only for n<dim, needs the proj diagonal-entry formula), the reset-recycle composition (needs a
--   density partial-trace/tensor-factor operator absent from DensitySem), the iterated-measurement↔
--   partial_meas_index endianness bijection, and COH-1.  DEN-iii full equality NOT claimed.
#check @FormalRV.QFT.SemiClassical.DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal
#print axioms FormalRV.QFT.SemiClassical.DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 98 — QFT STATUS RECLASSIFICATION (paper-grounded), and the resulting honest gap list.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   GE2021 §"The quantum Fourier transform" (arXiv:1905.09749, main.tex:525–533) settles the QFT status:
--   • main.tex:533 (verbatim): "Note furthermore that when we analyze the success probabilities of Shor's
--       algorithms, and the various derivatives, we assume the use of an ideal QFT even though the
--       implemented QFT is technically an approximation."
--   • main.tex:528–531: the QFT "can be implemented semi-classically … and interleaved with the controlled
--       modular multiplications … these control qubits may be recycled … the cost of implementing the QFT is
--       negligible."
--   CONSEQUENCE — a RECLASSIFICATION, not a new proof:
--   (1) The COHERENT (ideal) `liftedTwoRegQFT` success bound (Rounds 88/91, `ehMul_from_zero_prepScratch_success_concrete`,
--       `ge2021_success_bound_positive`) is PAPER-FAITHFUL FOR THE SUCCESS ANALYSIS — GE2021 analyzes success
--       on the ideal QFT, which is exactly what the formalization does.  This is NOT a formalization gap.
--   (2) The SEMI-CLASSICAL QFT (main.tex:528–531) is the RESOURCE implementation (its role = the recycled
--       qubit count).  Its exact equivalence to the ideal QFT is GE2021's OWN stated ASSUMPTION (approximation
--       error negligible) — GE2021 does NOT prove it, and neither do we.  "analyzed on ideal / implemented as
--       approximation."  We do NOT claim the implemented semi-classical circuit's success is proven.
--   (3) The R94–R97 semi-classical lemmas (`semiClassical_measurement_deferral`, `ladderLift_deferral`,
--       `controlled_Rz_comm`, `inverse_qft_phase_ladder_uc_eval_fold`, `prob_partial_meas_eq_embed_density_diagonal`)
--       are BEYOND-PAPER progress toward the exact equivalence GE2021 only assumes.  KEPT (not deleted), and
--       they do NOT claim the full semi-classical = ideal (DEN-iii) equality.
--   HONEST GAP LIST (post-reclassification):
--     • QFT success — PAPER-FAITHFUL (GE2021:533); the exact semi-classical=ideal equivalence (DEN-iii) is
--       BEYOND-PAPER / OPTIONAL, not a required gap.
--     • Lemma 1 / Lemma 2 (the lattice post-processing) — genuinely blocked: LLL / CVP absent from Mathlib.
--     • Cryptographic-scale `EHNoWrap` — genuinely open: number-theoretic order lower bound (ℓ = m−20).
--     • Gray-code optimized oracle — a separate optimized-circuit build (different from the verified oracle).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 99 — TWO-REGISTER semi-classical IQFT (STEP 3-5 of the O3 arc), OFFSET-LAYOUT FOUNDATIONS.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   `SemiClassicalTwoRegIQFT.lean` (NEW): the offset-layout foundations for lifting the CLOSED single-register
--   semi-classical IQFT Born-marginal identity (`semiClassicalSingleRegIQFT_bornMarginal_holds`) to the
--   TWO-REGISTER coherent `liftedTwoRegQFT a b t` (QFT.TwoRegisterQFT.CircuitMeasurement).  Goal (not yet
--   reached): a `scTwoReg a b t : BaseCom ((a+b)+t)` whose joint (a+b)-control Born marginal = that of
--   `liftedTwoRegQFT`, removing the coherent multi-control QFT overhead from the EH measured-density weld.
--   LANDED THIS ROUND (all #verify_clean, kernel-clean):
--     • Offset defs `scLadderAt / scStageAt / semiClassicalCountdownAt / scIQFTAt base w` — the single-register
--       stages placed on absolute wires [base, base+w) (fold over the ABSOLUTE control list so the raw fold
--       element is the control, aligning with the GENERAL `scCPhase_fold_coherent` / `c_eval_fold_crz_eq`).
--     • `scLadderAt_coherent` / `scStageAt_coherent` — the offset ladder/stage act COHERENTLY under the
--       high-block-measured `MeasFixed` invariant (offset analog of `scLadder_coherent`; REUSES the general
--       engine verbatim, no re-proof).
--     • `proj_comm_crzFold_H_At` — ★ the LOAD-BEARING OFFSET DEFERRAL: `proj t` commutes past the coherent
--       offset ladder `H(base+k)·crzFoldMatAt`, covering BOTH same-register (t=base+t', t'≠k) AND the
--       CROSS-register case (t in register A, ladder in register B) uniformly (disjoint-wire `H` commute +
--       diagonal `controlled_Rz`-fold commute).  This is the primitive the "defer register A past register
--       B's entire circuit" step folds next round.
--   STILL OPEN (next rounds, prose): the offset `h2fold` induction (`measFixed_conj` past the offset ladder
--   via `proj_comm_crzFold_H_At`), the CROSS-register measurement deferral fold (register-A measures past
--   register-B's whole countdown), the offset single-register Born landing, and the join via
--   `prob_partial_meas_twoRegQFTMeasState` + `uc_eval_twoRegQFT_kron`.  NO two-register marginal claim yet.
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scLadderAt_coherent
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scStageAt_coherent
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_crzFold_H_At
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_crzFold_H_At
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 100 — the OFFSET h2fold (STEP 3-5 continued): the offset countdown ≡ coherent, diagonally.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   `SemiClassicalTwoRegIQFT.lean` Round 2.  LANDED THIS ROUND (all #verify_clean, kernel-clean):
--     • `coherentLadderAt dim base w k : BaseUCom dim := (crzFoldUComAt ; H (base+k))` — the offset coherent
--       ladder packaged as an explicit BaseUCom, with `uc_eval_coherentLadderAt` proving
--       `uc_eval (coherentLadderAt …) = uc_eval (H (base+k)) · crzFoldMatAt` — the EXACT H-LAST matrix order
--       (matching scLadderAt = (fold ; H), NOT crzFold·H).  `uc_eval_crzFoldUComAt` bridges the UCom fold to
--       the matrix fold `crzFoldMatAt` (needs only dim>0 for the SKIP seed).
--     • `scStageAt_carries_measFixed` — ★ the INVARIANT CARRY: after one offset stage, EVERY already-measured
--       wire t < dim with t ≠ base+k STAYS MeasFixed.  t is an ARBITRARY distinct wire — NOT restricted to
--       same-register high controls — so it genuinely covers CROSS-register measured wires (register-A wire
--       while the stage acts in register B), the property the later register-A-past-register-B join consumes.
--       (measFixed_conj past coherentLadderAt via proj_comm_crzFold_H_At, then measFixed_measure_other.)
--     • `proj_comm_coherentLadderAt` / `proj_comm_coherentCountdownAt` / `measure_defers_countdownAt` — the
--       offset deferral engine (measure base+k defers past the whole coherent offset countdown; analogs of
--       proj_comm_ladder / proj_comm_countdown / measure_defers_countdown at absolute wire base+k).
--     • `h2foldAt_aux` / `h2foldAt` — ★★ the OFFSET H2-FOLD: for σ measured on the offset high block
--       {base+jj : k≤jj<w}, `semiClassicalCountdownAt dim base w k` and `embedU (coherentCountdownAt dim base
--       w k)` have the SAME computational diagonal; top-level h2foldAt is the k=w instance (invariant vacuous).
--       Mirrors the single-register h2fold_aux with a +base reindex; reuses the general density tools
--       (measure_defers_countdownAt, measure_diag_preserved) at absolute wire base+k.
--   STILL OPEN (next rounds): the CROSS-register deferral fold (register-A measures commute past register-B's
--   WHOLE circuit — consumes scStageAt_carries_measFixed's cross-register coverage + proj-proj disjoint
--   commute), the offset single-register Born landing (offset analog of the bit-reversal-front decomposition),
--   and the JOIN: two-register Born marginal = liftedTwoRegQFT via prob_partial_meas_twoRegQFTMeasState +
--   uc_eval_twoRegQFT_kron + iqft_correct.  NO two-register marginal claim yet.
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uc_eval_coherentLadderAt
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scStageAt_carries_measFixed
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.h2foldAt
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.h2foldAt

-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 101 — the OFFSET BORN LANDING (`scIQFTAt_diag`) + the JOIN SETUP (STEP 3 done; STEP 4-5 started).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   `SemiClassicalTwoRegIQFT.lean` Round 3.  LANDED THIS ROUND (all #verify_clean, kernel-clean):
--     • `map_qubits_controlled_Rz` / `map_qubits_H` — the ATOMIC `+base` reindex, DEFINITIONAL (`rfl`):
--       `map_qubits (fun r => base+r) (controlled_Rz q t θ) = controlled_Rz (base+q) (base+t) θ` and
--       `map_qubits (·+base) (H t) = H (base+t)`.  CONFIRMS the WATCH-(a) register-placement: the `(·+base)`
--       direction shifts BOTH control and target by `+base` (not `(base+·)`, no off-by-base) — the mapped gate
--       lands on the sub-register wires `[base,base+w)` EXACTLY.
--     • `map_qubits_ladder_loop_fold` / `uc_eval_map_qubits_inverse_qft_phase_ladder` — the `+base`-lifted real
--       ladder's `uc_eval` equals the offset `coherentLadderAt` (`= uc_eval (H (base+k)) · crzFoldMatAt`), via
--       an induction mirroring `inverse_qft_phase_ladder_loop_uc_eval_fold` through `map_qubits`.
--     • `uc_eval_map_qubits_countdown` — the `+base`-lifted real countdown's `uc_eval` equals `coherentCountdownAt`
--       (induction on kk; `map_qubits` over `UCom.seq` + the ladder reindex; needs `0<w` for the SKIP wire).
--     • `uc_eval_map_qubits_IQFT_decomp` — `uc_eval (map_qubits (·+base) (IQFT w)) = coherentCountdownAt · offset
--       bit-reversal` (KEY DECOMPOSITION offset: `real_QFTinv_layer_decomp` bitrev;countdown).
--     • `scIQFTAt_diag` — ★★★ STEP 3, THE REUSABLE OFFSET SINGLE-REGISTER DIAGONAL: for ALL σ, idx,
--       `c_eval (scIQFTAt dim base w) σ idx idx = c_eval (embedU (map_qubits (·+base) (IQFT w))) σ idx idx`.
--       Composes the offset bit-reversal at the front + `h2foldAt` (semiclassical ≡ coherent countdown diag) +
--       `uc_eval_map_qubits_IQFT_decomp`.  Both registers of the join consume THIS.
--     • `scTwoRegIQFT a b t := useq (scIQFTAt … 0 a) (scIQFTAt … a b)` — the two-register semi-classical IQFT
--       (register A `[0,a)`, register B `[a,a+b)`, target `[a+b,a+b+t)`).
--     • `scTwoRegIQFT_outerB_coherent` — ★ STEP 4-5 half: `scIQFTAt_diag` at the OUTER register-B channel turns
--       register B coherent (`map_qubits (·+a) (IQFT b)`), reducing the joint diagonal to
--       `c_eval (embedU U_B) (c_eval (scIQFTAt … 0 a) σ)`.  SOUND (a diagonal equality at the outermost channel).
--     • `scTwoRegIQFT_join_of_deferral` — ★★ STEP 5 MODULO the named crux: GIVEN `TwoRegDeferralObligation`
--       (register-A measures on `[0,a)` commute past register-B's H-mixing unitary `U_B` on `[a,a+b)`, as a
--       density channel), the join CLOSES to a fully coherent two-register IQFT diagonal (deferral swap +
--       `scIQFTAt_diag` at base 0).  Shows the deferral is the SOLE remaining piece.
--   THE WALL (WATCH-(b), Round 4): `TwoRegDeferralObligation a b t` is NOT proven — it is a GENUINE
--   measure-DEFERRAL, NOT a diagonal-compose (`U_B`'s Hadamards mix register-A off-diagonals into the diagonal,
--   so `scIQFTAt_diag` cannot be applied to register A under `U_B`).  Discharging it needs a DISJOINT-REGION
--   `proj t` (`t<a`) vs `uc_eval U_B` commute NOT in the repo yet: only proj-vs-single-qubit-gate
--   (`proj_comm_H_disjoint`) exists; register B's IQFT contains CNOTs, so proj-vs-CNOT-disjoint (+ its lift
--   through the whole IQFT and through register A's embedU/measure fold via `measure_embedU_comm`) is the Round-4
--   build.  NO two-register unconditional marginal claim yet — the join is conditional on the named obligation.
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scIQFTAt_diag
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_outerB_coherent
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_join_of_deferral
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scIQFTAt_diag
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_join_of_deferral
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 101 — TWO-REGISTER semi-classical IQFT (STEP 3-5 of the O3 arc) — OBLIGATION DISCHARGED, JOIN
--     CLOSED, BORN MARGINAL LANDED.  `SemiClassicalTwoRegIQFT.lean` Round 4.  THE WALL OF ROUND 3 IS GONE.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   All #verify_clean, kernel-clean (axioms ⊆ {propext, Quot.sound, Classical.choice}), no sorry/native_decide.
--     • `proj_comm_disjoint_region` (WATCH-(a)) — TARGET 1: for `t < a`, `proj t` commutes past
--       `uc_eval U_B` with `U_B = map_qubits (·+a) (IQFT b)`.  REAL WIRE-DISJOINTNESS: `t < a` and EVERY gate
--       wire of `U_B` is `≥ a`.  `IQFT b` contains genuine CNOTs (bit-reversal SWAP = CNOT triples +
--       controlled_Rz CNOTs); the CNOT-disjoint base case is `pad_u_comm_uc_eval_of_fresh`, whose `app2`
--       branch is `pad_u_pad_ctrl_disjoint_comm dim t (a+m) (a+n) … (t≠a+m)(t≠a+n)` — the two CNOT-wire
--       disequalities from `is_fresh_map_qubits_add` (dim-generic `+a`-shift freshness) via `t < a` and
--       `a+m, a+n ≥ a > t`.  NOT a same-wire identity, NOT vacuous (smoke-tested at a=2,b=3 where IQFT 3 has
--       CNOTs).
--     • `uComm_defers` (WATCH-(b)) — the general channel-deferral engine over ALL four `BaseCom`
--       constructors: `V` commutes past `c_eval A` given `UComm V A`, INCLUDING the `meas`/`measure` nodes —
--       `conj_move_local` moves `V` past BOTH projectors `proj n false`/`proj n true` at each measurement.
--       This is the point: `U_B` genuinely DEFERS past register A's MEASUREMENTS, not just its unitary stages.
--     • `uComm_scIQFTAt_reg0` — `UComm (uc_eval U_B) (scIQFTAt … 0 a)`: descends register A's structure
--       (bit-reversal prefix via `UB_comm_regA0` = whole well-typed CNOT cascade; each ladder `H (0+k)` and
--       `scCPhase` `Rz θ (0+k)` `pad_u`-leaves via `UB_comm_padA`; measured wires `0+k, jc < a` via
--       `proj_comm_disjoint_region`).
--     • `twoRegDeferral_holds` — TARGET 2: `TwoRegDeferralObligation a b t` PROVEN (was the named obligation).
--     • `scTwoRegIQFT_join` — TARGET 3: the join CLOSES — `scTwoRegIQFT` diagonal = coherent
--       `embedU (IQFT_a) ; embedU (IQFT_b)` diagonal, UNCONDITIONALLY (deferral now a theorem).
--     • `semiClassicalTwoRegIQFT_bornMarginal_holds` — TARGET 4: `SemiClassicalTwoRegIQFTBornMarginal a b t`
--       PROVEN — the measured/feed-forward semi-classical two-register IQFT's fibre-summed diagonal Born
--       marginal on the `(a+b)` control qubits equals `prob_partial_meas` of the coherent two-register IQFT
--       run `uc_eval (coherentTwoRegU a b t) · ψ` (via `scTwoRegIQFT_join_coherentU` + `Finset.sum_congr` +
--       `prob_partial_meas_eq_embed_density_diagonal`).  SINGLE-register coherent-QFT overhead removed on BOTH
--       registers, control-register Born statistics unchanged.  Slots into the EH weld's QFT stage
--       (`ehMul_from_zero_measured_density_success_BennettRev`) at a=prefixW(widthsOf(ℓ+m)…),
--       b=prefixW(widthsOf ℓ…), t=eBaseDefaultVMul…  UNCONDITIONAL — no remaining named obligation.
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_disjoint_region
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.twoRegDeferral_holds
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_join
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_holds
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.twoRegDeferral_holds
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_holds
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 102 — TWO-REGISTER Born marginal RE-STATED against the REPO'S `liftedTwoRegQFT` (STEP 3-5 arc,
--     the LITERAL slot-in).  `SemiClassicalTwoRegIQFT.lean` Round 5.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   All #verify_clean, kernel-clean (axioms ⊆ {propext, Quot.sound, Classical.choice}), no sorry/native_decide.
--   Round 4 landed the Born marginal against the AGENT-LOCAL `coherentTwoRegU a b t := U_B ; U_A`; the EH weld,
--   however, measures the REPO'S `QFT.TwoRegisterQFT.liftedTwoRegQFT a b t = map_qubits id (twoRegQFT a b)` with
--   `twoRegQFT a b = (map id (IQFT a)) ; (map (a+·)(IQFT b))` — the OPPOSITE `seq` order, `+t`-lifted.  Round 5
--   closes that gap so the identity slots in LITERALLY.
--     • `map_qubits_comp_local` — structural `map_qubits g ∘ map_qubits h = map_qubits (g∘h)` (local re-derivation
--       of `CFS.map_qubits_comp`; avoids a heavy cross-track import).
--     • `coherentTwoRegU_eq_lifted` — ★★ TARGET 1: a GENUINE `uc_eval` MATRIX EQUALITY
--       `uc_eval (coherentTwoRegU a b t) = uc_eval (liftedTwoRegQFT a b t)` (both = `IQFT_a ⊗ IQFT_b ⊗ I_t`).
--       PROVEN, not asserted: `uc_eval_seq` turns each `seq` into an honest matrix product; the `+t` lift of
--       `twoRegQFT` collapses to the two register factors (`map_qubits`-over-`seq` + `map_qubits_comp_local`);
--       `(fun q=>q)=(fun r=>0+r)` (`Nat.zero_add`) reconciles register A; and the SOLE nontrivial step is the
--       disjoint-register ORDER SWAP `U_A · U_B = U_B · U_A`, done by `UB_comm_regA0` ALONE (register A `IQFT a`
--       is well-typed on wires `< a`; register B lives on wires `≥ a`).  No cast, no defeq-`decide`.
--     • `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` — ★★★ TARGET 2: `SemiClassicalTwoRegIQFTBornMarginal_lifted
--       a b t` PROVEN — the literal semi-classical `scTwoRegIQFT a b t`'s fibre-summed diagonal Born marginal on
--       the `(a+b)` control qubits equals `prob_partial_meas` of the coherent run
--       `uc_eval (liftedTwoRegQFT a b t) · ψ` (SAME `scTwoReg` witness as Round 4, rewritten through
--       `coherentTwoRegU_eq_lifted`).  The RHS is now the EXACT object the closed EH weld's QFT stage measures:
--       `ehMul_from_zero_measured_density_success_BennettRev` at a=prefixW(widthsOf(ℓ+m)…), b=prefixW(widthsOf ℓ…),
--       eB=eBaseDefaultVMul… — so the semi-classical (measured/fed-forward) marginal drops the multi-control
--       coherent QFT overhead with NO change to control-register Born statistics.  Closed EH weld files UNTOUCHED.
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentTwoRegU_eq_lifted
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentTwoRegU_eq_lifted
#print axioms FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds

-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 103 — O1 DENSITY PARTIAL-TRACE + RESET-FACTORIZATION built (`FormalRV/Core/DensityPtrace.lean`, NEW).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   The recycled/semi-classical QFT (`recycledIterMeas`, the ~20M-qubit width linchpin) reuses ONE control qubit
--   across stages via measure-and-`X`-reset.  The DEN-iii "RESET-RECYCLE COMPOSITION" residual (SemiClassicalQFT
--   §iii, SemiClassicalQFTMarginal O1) demanded that measure+reset return qubit 0 to a clean `|0⟩⟨0|` PRODUCT
--   factor — needing a density partial-trace/tensor-factor operator `DensitySem` LACKED.  That operator now EXISTS,
--   all kernel-clean (axioms ⊆ {propext, Quot.sound, Classical.choice}), no sorry/native_decide:
--     • `ptraceFirst a b ρ : Square b` — partial trace over the leading `a` (MSB) qubits (repo `kronSq`/`kron_vec`
--       convention: first `a` wires = HIGH bits); linearity (`_add/_smul/_zero/_sub`).
--     • `trace_kronSq : trace (A ⊗ B) = trace A · trace B`; `ptraceFirst_kronSq : ptraceFirst (kronSq A B) =
--       (trace A) • B` — the `ptrace_kron` tensor-factor law.
--     • `pad_u_zero_factor : pad_u (1+t) 0 M = kronSq M I` (leading-qubit gate = M ⊗ I); `proj_zero_factor`.
--     • `reset_factorization : c_eval (Com.meas 0 (embedU (X 0)) cskip) σ = kronSq |0⟩⟨0| (ptraceFirst 1 t σ)` —
--       ★★ the load-bearing lemma, UNCONDITIONAL (the measurement removes the leading coherences, so no
--       diagonality hypothesis is needed; strictly STRONGER than the earlier support-only `reset_forces_zero`).
--   SCOPE (honest): O1 is CLOSED.  The full DEN-iii equality (recycled Born marginal = coherent) STILL requires
--   the two genuinely-separate walls it does NOT touch — O2 INDEX ALIGNMENT (Griffiths–Niu endianness bijection)
--   and O3/COH-1 CROSS-LADDER REGROUP (a coherent-side matrix identity blocked by non-diagonal `H` gates of other
--   ladders).  Also `recycledIterMeas` is NOT yet connected to the closed FULL-WIDTH capstone
--   `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` (that capstone proves the in-place-measured full-width
--   `scTwoRegIQFT`, a different object from the width-reduced recycled circuit).  So the ~20M-qubit success
--   transfer is UNBLOCKED at O1 but NOT delivered; it remains gated on O2 + O3.
--   ⚠️⚠️⚠️ UPDATE 2026-07-20 — THE RECYCLED-TWO-REGISTER CRUX ROUTE IS ABANDONED (FALSE GOAL).  The record↔coherent
--   marginal crux `RecycledTwoRegCapstone.RecMarginalIdentitySingle` (the residual the whole recycled-two-register
--   capstone reduces to) is DEFINITIVELY FALSE for a ≥ 2.  Its recycled object `recCohStageMat`'s feed-forward
--   crz-fold targets the reused |0⟩ control wire, so the QFT controlled-phases VANISH (kernel-proven
--   `RecMarginalScratch.recCrzFold_id_of_wire0_support`) — the recycled record-marginal is ANGLE-INDEPENDENT while
--   the coherent IQFT is angle-DEPENDENT (`ladderAngleAt = -π/2^gap`).  Numerics (real angles,
--   `.autoresearch/full_bridge_check.py`): a=1 holds 5.6e-17, a=2 FALSE 9.9e-2, a=3 FALSE 5.0e-2.  ROOT CAUSE:
--   `recCohStageMat` is MISSING the phase-loading (controlled-U / input-onto-wire-0) a faithful semiclassical
--   recycled QFT needs.  See the ⚠ banners on `recCohStageMat` / `RecMarginalIdentitySingle` / `recycledLadderFold`.
--   ⇒ the ~20M-qubit resource refinement is NOT closed by this route (never was CLAIMED here — correctly kept open).
--   NOTHING ABOVE (Tiers 1/2/3, the GE2021 EH-oracle correctness, the coherent-QFT results) depends on it; all
--   UNAFFECTED.  A faithful recycled QFT would need re-modeling the phase-loading (a separate future effort).
#check @FormalRV.Core.DensityPtrace.ptraceFirst_kronSq
#check @FormalRV.Core.DensityPtrace.reset_factorization
#print axioms FormalRV.Core.DensityPtrace.ptraceFirst_kronSq
#print axioms FormalRV.Core.DensityPtrace.reset_factorization
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 104 — RESET-RECYCLE COMPOSITION for `recycledIterMeas` via O1 (`RecycledTargetMarginal.lean`, NEW).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   TIER A — the ~20M-qubit recycled one-control QFT, routed through the FULL-WIDTH intermediate so the O3
--   coherent cross-ladder regroup is NEVER invoked.  O1 (`reset_factorization` + `ptraceFirst_kronSq`) is now
--   COMPOSED into the recycled loop, all kernel-clean (axioms ⊆ {propext, Quot.sound, Classical.choice}):
--     • `recycledStage_reset_factor` — STAGE MATCH (Target 1): one recycled stage = `kronSq |0⟩⟨0|
--       (ptraceFirst₁ (post-H, post-phase state))`; the reset returns wire 0 to a CLEAN `|0⟩⟨0|` product, so the
--       next stage sees a FRESH `|0⟩` control.  Pure O1, no O3.
--     • `recycledStage_on_fresh` — the FRESH-FORM INVARIANT: one stage on `kronSq |0⟩⟨0| τ` returns
--       `kronSq |0⟩⟨0| (stageTargetChannel τ)`.  Reusing wire 0 = allocating a fresh `|0⟩` ancilla per stage.
--     • `recycledIterMeas_on_fresh` — ★★ THE RESET-FOLD BRIDGE (Target 3, the CROSS-DIMENSION crux): the whole
--       `nStages`-stage recycled circuit (dim `1+t`) on fresh input = fresh form of the pure WORK-REGISTER fold
--       `targetFold` (dim `t`).  A GENUINE density equivalence, NOT a same-dim cast / diagonal-compose — the
--       induction PEELS the `1+t` density to a `Square t` object, O1 growing/shrinking by a fresh `|0⟩` ancilla
--       each step.  WATCH (b): O3 not used (fold induction closed by `recycledStage_on_fresh` = O1).
--     • `recycled_work_marginal_eq_targetFold_diag` — the work-register Born marginal = `targetFold` diagonal.
--     • `partial_meas_index_split_reexport` — O2 (`outcomeSplitEquiv`) index alignment re-exported (Target 2).
--   ★ HONEST SCOPE / WALL (reported, NOT forced): `recycledIterMeas`'s reset is measure-and-FORGET
--   (`Com.meas 0 (X 0) cskip`) — the joint (a+b)-bit CONTROL-OUTCOME tuple is NOT stored in the `1+t` density
--   (wire 0 is `|0⟩` after every reset).  So the "recycled iterated-outcome distribution = full-width
--   `scTwoRegIQFT` joint-outcome distribution" is NOT reachable from this object by ANY O1+O2 argument — the
--   joint outcome literally is not there.  What O1 delivers (and §1–§5 prove) is the WORK-REGISTER marginal.
--   An OUTCOME-RECORDING variant — reset replaced by `Com.meas 0 (CNOT 0 rⱼ ; X 0) cskip` copying the bit onto a
--   fresh recorded wire `rⱼ` before reset — WOULD close the joint claim (reset-fold grows by the recorded wire,
--   O2 reads the recorded tuple as `partial_meas_index`); that is a genuine ADDED record gate, scoped out and
--   named precisely.  So the width payoff's TARGET-register statistics are unconditional; the joint control-
--   outcome transfer remains gated on the (named) outcome-recording gate — O3 avoided throughout.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycledStage_reset_factor
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycledIterMeas_on_fresh
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycled_work_marginal_eq_targetFold_diag
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycledIterMeas_on_fresh

-- ★★★ Round 105 — TRACK B, ROUND 1: the OUTCOME-RECORDING recycled stage (`RecycledOutcomeRecord.lean`, NEW).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════
--   Closes the OUTCOME-RECORDING gate that `RecycledTargetMarginal.lean` §6 named as the way to lift the
--   recycled WORK-REGISTER marginal (Track A) to the JOINT (a+b)-bit CONTROL-OUTCOME distribution (needed for the
--   EH measured-density weld).  Track A's `recycledIterMeas` is measure-and-FORGET (`Com.meas 0 (X 0) cskip`) — the
--   joint outcome is NOT in its `1+t` density.  This round BUILDS the recording variant that COPIES each
--   already-collapsed control bit onto a fresh RECORD wire BEFORE resetting.  All kernel-clean (axioms ⊆
--   {propext, Quot.sound, Classical.choice}; no sorry / native_decide / admit / new axiom):
--     • `recordResetBody ctrl rec` = `embedU (CNOT ctrl rec) ; embedU (X ctrl)`; `recycledStageRec` / the
--       `nStages`-fold `recycledIterMeasRec` (all well-typed, `_wellTyped` lemmas).
--     • ★ THE WATCH POINT (the CNOT copies an ALREADY-COLLAPSED bit, NOT a live superposition) — a THEOREM:
--       `recycledStageRec_c_eval` unfolds the recording gate `Com.meas ctrl (recordResetBody) cskip` into its
--       DEFINITIONAL two-branch density form `c_eval(recordResetBody)(p₁·σ₁·p₁†) + (p₀·σ₁·p₀†)`, so the CNOT acts
--       on the branch ALREADY PROJECTED onto `ctrl = |1⟩`.  `recordBranch_true_ctrl_fixed` /
--       `recordBranch_false_ctrl_fixed` prove each branch carries a DEFINITE (classical) control bit
--       (`proj ctrl _ b · (p_b σ p_b†) = p_b σ p_b†`, idempotent absorption) — the collapse is the projector
--       structure of `Com.meas` established BEFORE the CNOT (scCPhase measures `ctrl` first), not an assumption.
--     • ★★ THE RESET HALF (WATCH-point (a), reused): `proj_comm_CNOT_control` (the control-wire projector commutes
--       with `CNOT ctrl rec`, basis action) ⇒ `recordResetBody_true_branch_resets_ctrl` (the record body's `X ctrl`
--       forces `ctrl` back to `|0⟩` AFTER the CNOT copies the bit) ⇒ `recycledStageRec_ctrl_reset`: the WHOLE
--       recording stage returns `ctrl` to the `|0⟩` subspace for ANY input.  So wire `ctrl` is a reusable `|0⟩`
--       after each stage (width payoff preserved), while the outcome is now RECORDED on `rec` (not discarded).
--   ★ HONEST SCOPE: this is a RESOURCE-realism certification (the paper's own assumption), NOT algorithm
--   correctness (CLOSED full-width in `SemiClassicalTwoRegIQFT.lean`).  Round 1 = the recording CIRCUIT + the
--   collapsed-bit-copy THEOREM + the per-branch |0⟩-reset facts.  Round 2 folds `ctrl` out via O1 `ptraceFirst`
--   over the ADDED record wire; Rounds 3-5 bridge the recorded tuple to full-width `scIQFTAt` joint
--   `partial_meas_index` (O2) and compose with `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`.  O3 (the
--   coherent cross-ladder regroup) is NEVER invoked.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_c_eval
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordBranch_true_ctrl_fixed
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_ctrl_reset
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_c_eval
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_ctrl_reset

-- ★★★ Round 106 — TRACK B, ROUND 2: the RECORDING RESET-FACTORIZATION and its FOLD (`RecycledOutcomeRecord.lean`).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   Upgrades R105's |0⟩-SUPPORT recycle invariant to the FULL O1 tensor factorization — but, CRUCIALLY, the
--   reduced factor GENUINELY RECORDS the measured bit on `rec`, NOT the discarding partial trace of Track A's
--   `reset_factorization` (which would silently rebuild the FORGETFUL circuit and defeat the whole capstone).
--   All kernel-clean (axioms ⊆ {propext, Quot.sound, Classical.choice}; no sorry / native_decide / admit / new axiom):
--     • ★★★ TARGET 1 `record_reset_factorization` — `c_eval (Com.meas 0 (CNOT 0 rec ; X 0) cskip) σ =
--       kronSq proj0 (recordedReduced t rec σ)`: the reused control (wire 0) factors OUT as a clean |0⟩⟨0| product,
--       and `recordedReduced` = `ptraceFirst 1 t (CN·(p₁σp₁†)·CN†) + ptraceFirst 1 t (p₀σp₀†)` — a SUM OF THE TWO
--       MEASURED BRANCHES with the CNOT `CN = uc_eval(CNOT 0 rec)` EXPLICIT.  HOW `rec` records the bit:
--         · the `ctrl = |1⟩` branch runs through `CNOT 0 rec` which — `ctrl` a definite `1` (R105 §3) — FLIPS `rec`,
--           WRITING `rec = 1` (for fresh `rec = |0⟩`); the CNOT is IN the reduced factor, so the value SURVIVES;
--         · the `ctrl = |0⟩` branch (`cskip`) leaves `rec` UNTOUCHED, WRITING `rec = 0`.
--       Only the LEADING recycled `ctrl` wire is traced out; `rec` lives in the trailing block and is KEPT.
--       Supporting O1 lemmas: `ptrace_leading_unitary_conj` (the `X 0` reset is INVISIBLE to the ctrl-trace, since
--       `σx† σx = 1` — cyclicity on the discarded subsystem, so the `X`-reset does NOT disturb the `rec` record);
--       `proj0_conj_eq_kronSq` / `ptraceFirst_proj0_conj` / `ctrl0_supported_kronSq_proj0` (a ctrl=0-supported
--       density RECONSTRUCTS as `kronSq proj0 (ptraceFirst 1 t D)`); the two-sided support from
--       `recordMeas_ctrl_reset` (LEFT, R105) + `recordMeas_ctrl_reset_right` (RIGHT, NEW mirror).
--     • ★★★ TARGET 2 `recycledStageRec_factorization` — one WHOLE recording stage (`H ; scCPhase ; record-reset`)
--       factors as `kronSq proj0 (recordedReduced t rec (stagePrefixState …))`: Target 1 composed with the
--       `H ; scCPhase` prefix (which acts on ctrl/tgt, disjoint from `rec`).
--     • ★★★ TARGET 3 `recycledIterMeasRec_factorization` — the WHOLE (n+1)-stage recorded fold factors as
--       `kronSq proj0 (ptraceFirst 1 t (fold output))`: the reused control returns to |0⟩ after the LAST stage
--       (`recycledIterMeasRec_fold_ctrl_reset[_right]`, for ANY input — so each stage starts fresh, the recycle),
--       while EVERY distinct record wire `rec j` (in the trailing block) KEEPS its recorded bit ⇒ the joint
--       (n+1)-bit control-outcome tuple lives on the record wires, NOT discarded.  Recording analog of Track A's
--       `RecycledTargetMarginal.recycledIterMeas_on_fresh` (which discards the outcome).
--   ★ O3 (the coherent cross-ladder regroup) is NEVER invoked — everything is O1 (`ptraceFirst`) + R105's per-stage
--   recycle invariant.  Rounds 3-5 (open) bridge the recorded tuple to full-width `scIQFTAt` joint
--   `partial_meas_index` (O2) and compose with `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`.
--   ★ NON-VACUITY GUARD `cnot_records_bit`: on a basis state with `ctrl = |1⟩` (definite) and a FRESH
--   `rec = |0⟩`, `CNOT 0 rec` maps `|f⟩ ↦ |update f rec true⟩` — it FLIPS `rec` to `1`, CERTIFYING the recording
--   is genuine (the reduced factor carries the WRITTEN bit, NOT the discarding partial trace which has no CNOT).
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.record_reset_factorization
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.cnot_records_bit
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_factorization
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledIterMeasRec_factorization
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.record_reset_factorization
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledIterMeasRec_factorization

-- ★★★ Round 107 — TRACK B, ROUND 3: the O2 INDEX ALIGNMENT (`RecycledOutcomeRecord.lean`, §5f–§5h).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   Builds the ENDIANNESS BIJECTION between the recorded joint control outcome (on the `a+b` record wires, R106)
--   and the full-width `scTwoRegIQFT`'s leading-control joint index read by `partial_meas_index` — setting up
--   R4's Born-marginal bridge.  All kernel-clean (axioms ⊆ {propext, Quot.sound, Classical.choice}; no sorry /
--   native_decide / admit / new axiom):
--     • ★ TARGET 1 `recordWiresEquiv a b t : Fin (2^(a+b)) × Fin (2^((a+b)+t-(a+b))) ≃ Fin (2^((a+b)+t))` — a
--       GENUINE `Equiv` (BOTH round-trips: `.left_inv` / `.right_inv`, via `kron_vec_high_combine` /
--       `kron_vec_low_combine` / `kron_vec_combine_high_low`), reusing the O2 `outcomeSplitEquiv` at `s := a+b`,
--       `dim := (a+b)+t`.  It reads the recorded joint control outcome `o` as the HIGH `a+b` bits and the target
--       slice `y` as the LOW `t` bits.  NOT a one-directional map, NOT a cast.
--     • `recordWiresEquiv_apply` — the forward value is EXACTLY `o·2^t + y` (the MSB-first packing).
--     • ★★ TARGET 2 `recordWiresEquiv_eq_partial_meas_index` — the split IS `partial_meas_index`:
--       `partial_meas_index h_dvd ⟨o,_⟩ y = recordWiresEquiv a b t (⟨o,_⟩, cast y)` (from `partial_meas_index_eq_split`).
--       So transporting a recorded outcome `o` across `recordWiresEquiv` lands on the LITERAL full-width slot the
--       two-register Born marginal sums over — the bit-order alignment is a THEOREM, not a reinterpretation.
--     • `controlSplit_div_eq` — `2^((a+b)+t) / 2^(a+b) = 2^t` (the target-slice count per joint outcome).
--   ★ THE WATCH POINT (endianness): BOTH sides are MSB-first with stage-`j` ↔ control-wire-`j`.  Full-width: wire 0
--   is the MSB of `s` (`funbool_to_nat_block_split` — wire 0 weight `2^(dim-1)`); `partial_meas_index` puts `s` in
--   the high `a+b` bits.  Recorded: stage 0 is recorded FIRST = the MSB of the record-tuple.  So the two orderings
--   COINCIDE and `recordWiresEquiv` needs NO nontrivial bit permutation between the two `Fin (2^(a+b))` control
--   indices — it is exactly the register split, and the split IS `partial_meas_index`.
--     • R4 OBLIGATION (superseded — see Round 107.5): the OLD `R4RecordedMarginalBridge` was FALSE (its LHS
--       summed the FULL diagonal = trace = 1, `o`-independent; conflated `t`=record+target with `t`=target-only).
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv_apply
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv_eq_partial_meas_index
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.controlSplit_div_eq
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv_eq_partial_meas_index

-- ★★★ Round 107.5 — TRACK B, CORRECTIVE (R3.5): fix the two R3 defects (`RecycledOutcomeRecord.lean`, §5h–§5j).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   DEFECT-2 (record → control ENDIANNESS, proven this round — no longer deferred).  All kernel-clean:
--     • ★★ `recTupleEquiv c : (Fin c → Bool) ≃ Fin (2^c)` — a GENUINE `Equiv` reading the stage-ordered record
--       tuple MSB-first (stage 0 = MSB, `funbool_to_nat`), inverse `nat_to_funbool`, BOTH round-trips proven
--       (`funbool_to_nat_nat_to_funbool` + `funbool_to_nat_agree` digit-uniqueness / `funbool_to_nat_congr`).
--     • `recTupleEquiv_apply` — forward value = `funbool_to_nat` (MSB-first packing).
--     • ★★ `record_bits_are_leading a b T f` — the record wires ARE the LEADING `a+b` bits: `funbool_to_nat
--       ((a+b)+T) f = (recTupleNat value of first a+b bits)·2^T + (target bits)` (pure `funbool_to_nat_block_split`).
--     • ★★ `recTuple_is_leading a b T` — the record-tuple control value `o` lands on `partial_meas_index h_dvd o y
--       = o·2^T + y` (the HIGH `a+b` bits), via `partial_meas_index_eq_split` (O2).  NO nontrivial bit permutation.
--   DEFECT-1 (the corrected R4 bridge — a REAL `o`-dependent control-marginal, T-matched) + TARGET 4:
--     • `R4RecordedMarginalBridge'` (Prop, R4's obligation) — `P(record = o)` [record-wire diagonal of
--       `ρ_rec_joint := ptraceFirst 1 ((a+b)+T) (…)` at the `partial_meas_index` slot `o`, summed over the `T`
--       TARGET slices `y` ONLY] = the full-width `partial_meas_index`-sliced diagonal at the SAME `o`.  BOTH sides
--       read the same `o·2^T+y` slot of a `Square ((a+b)+T)` (no cast); distinct `o` select DISJOINT `2^T`-blocks,
--       so this is a genuine marginal, NOT the o-independent full trace.  `T` target count SHARED by both sides.
--     • `R4PerTermMatch` (Prop) — the TRUE R4 sub-goal: the per-`(o,y)` diagonal equality R4 proves by per-stage
--       conditional matching (recorded stage `j`'s bit = full-width control wire `j`'s measured bit, O1 + endianness).
--     • ★★ `r4PerTermMatch_implies_bridge` (THEOREM) — `R4PerTermMatch → R4RecordedMarginalBridge'` by
--       `Finset.sum_congr` over the `T` target slices: the corrected bridge is EXACTLY the `y`-sum of the real,
--       `o`-dependent per-term match.  O3 is NEVER invoked.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recTupleEquiv
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.record_bits_are_leading
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recTuple_is_leading
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.R4RecordedMarginalBridge'
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.R4PerTermMatch
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.r4PerTermMatch_implies_bridge
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recTupleEquiv
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recTuple_is_leading
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.r4PerTermMatch_implies_bridge

-- ★★★ Round 108 — TRACK B, R4 STEP-0: THE STRUCTURAL WALL (`RecycledOutcomeRecord.lean`, §5k).  HONEST STOP.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   ⚠️ R4 (proving `R4PerTermMatch … scTwoReg …` with the ONLY `scTwoReg` that lands the capstone,
--   `scTwoReg := SemiClassicalTwoRegIQFT.scTwoRegIQFT a b T`, and composing with
--   `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`) IS BLOCKED by a GENUINE circuit-structure mismatch,
--   NOT a missing proof.  The recycled circuit `recycledIterMeasRec` (this file) applies exactly ONE `scCPhase`
--   per stage; the full-width `scTwoRegIQFT` is built from `SemiClassicalTwoRegIQFT.scStageAt`, whose per-stage
--   `scLadderAt` is a LADDER — a fold of `(w-1-k)` `scCPhase` gates (each already-measured higher wire feeding a
--   phase onto the wire about to be measured).  They do NOT compute the same channel:
--     • RECYCLED stage: `H ctrl ; scCPhase ctrl (tgt j) (θ j) ; record-reset`  — 1 phase, control = measured wire.
--     • FULL-WIDTH stage k: `[FOLD jc∈[k+1,w): scCPhase jc (base+k) …] ; H(base+k) ; measure(base+k)` — (w-1-k)
--       phases, controls = already-measured HIGHER wires, target = wire being measured, H LAST.
--   DEMONSTRATED (all kernel-clean, axioms `[]`, `decide`/`rfl` — a fact ABOUT the real circuit families):
--     • `recycledPhaseCount (a+b) = a+b`;  `countdownPhaseCount w = ∑_{k<w}(w-1-k) = w(w-1)/2`.
--     • `countdownPhaseCount 4 = 6`;  `recycled_ne_ladder_phaseCount : recycledPhaseCount 4 ≠ countdownPhaseCount 4`
--       (4 ≠ 6);  `recycled_lt_ladder_phaseCount` (4 < 6) — a CONCRETE non-vacuous witness at the smallest
--       GE2021-regime width `a+b = 4`.  (Counts coincide ONLY for `a+b ≤ 3`; the GE2021 regime is `a+b ≈ 3n`.)
--   WHY IT IS REAL PHYSICS: Griffiths–Niu requires each measured outcome to feed a phase onto EVERY later-measured
--   wire (the `(w-1-k)`-gate ladder).  One `scCPhase` per stage cannot supply that multi-source accumulation for
--   `w ≥ 4`; the feed-forward direction is even opposite.  So `R4PerTermMatch … scTwoRegIQFT …` is FALSE as
--   stated, and NO `θ`/`tgt` schedule for the present recycled circuit reconciles them.
--   THE REAL REMAINING WORK (option (a), NOT built — a fresh circuit + fresh proof, honest next round): REDEFINE
--   the recycled stage as a PER-STAGE SUB-FOLD `recycledLadderStageRec` of `scCPhase` from the already-RECORDED
--   wires `rec (k+1)…rec(w-1)` onto the reused control before its `H`+measure (reproducing `scStageAt`'s ladder
--   with the recorded bits as the "already-measured higher wires" — the recorded bits ARE available, that is
--   exactly what R1–R3's recording machinery provides), then re-prove the R1–R3 factorization/endianness chain
--   over the sub-fold.  Feasible, but a NEW object; smuggling the single-phase circuit past `R4PerTermMatch`
--   would be a FALSE theorem.  NON-VACUITY of R106/R107/R107.5 is UNAFFECTED (they are true facts about the
--   recording circuit as such); only the R4 BRIDGE-to-`scTwoRegIQFT` requires the corrected object.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledPhaseCount_eq
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.countdownPhaseCount_four
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycled_ne_ladder_phaseCount
#check @FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycled_lt_ladder_phaseCount
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycled_ne_ladder_phaseCount

-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 109 — TRACK B, LADDER REDO: STEP-0 CLOSED (`RecycledLadderCapstone.lean`).  The R108 wall REMOVED.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   R108 named the wall precisely: the OLD `recycledIterMeasRec` applies ONE `scCPhase` per stage, whereas the
--   full-width `scStageAt` applies a LADDER of `w−1−k`; `recycled_ne_ladder_phaseCount` proved `4 ≠ 6`, so
--   `R4PerTermMatch … scTwoRegIQFT …` was FALSE for the old object.  Round 109 builds the CORRECTED object
--   `RecycledLadderCapstone.recycledLadderStageRec` — a stage `k` that applies a PER-STAGE SUB-FOLD of `scCPhase`
--   FROM the already-RECORDED wires `rec (k+1)…rec(w−1)` INTO the reused control wire `0`, then `H 0`, then the
--   R1–R3 record-reset tail (`recordResetBody 0 (rec k)`) — and CLOSES the STEP-0 correspondence to `scStageAt`.
--
--   STEP 0, PART 1 — THE PHASE-COUNT MATCH (the obstruction, GONE, all kernel-clean):
--     • `recycledLadderPhaseCount_eq_countdown` : `recycledLadderPhaseCount w = countdownPhaseCount w = w(w−1)/2`
--       (the OLD object had `w`).  Per-stage `recycledLadderStagePhaseCount_eq` (= `ladderStagePhaseCount w k`).
--     • `recycledLadderPhaseCount_four = 6` and `recycledLadder_eq_ladder_phaseCount : recycledLadderPhaseCount 4
--       = countdownPhaseCount 4` — the SAME `6` where the old object failed `4 ≠ 6`.  The R108 wall is an EQUALITY.
--
--   STEP 0, PART 2 — THE PER-STAGE STRUCTURAL CORRESPONDENCE TO `scStageAt` (all kernel-clean):
--     • `recycledLadderFold_coherent` / `recycledLadderStageRec_coherent` : under `MeasFixed` on the record
--       wires, the recycled ladder acts as `H 0 · (recCrzFold · σ · recCrzFold†) · H 0†` fed to the recording
--       reset — the EXACT structural mirror of `scStageAt_coherent`'s `H(base+k) · crzFold · σ · crzFold† ·
--       H(base+k)† ; measure(base+k)`, differing ONLY in the RESET TAIL (record onto `rec k` vs measure-forget).
--       Uses the GENERALISED (control-map) engine lemmas `scCPhase_recFold_coherent` + `c_eval_recFold_crz_eq`
--       + `measFixed_recFold` (strictly more general than the `g = id` engine; the record bits are the classical
--       controls via `scCPhase_coherent_on_measfixed`).
--     • `recCrzFold_eq_crzFoldMatAt` — THE UN-FAKEABLE MATRIX WITNESS: with record wires at `base+jc`, target
--       `base+k`, angle `ladderAngleAt base k (base+jc)`, the recycled coherent fold is LITERALLY `crzFoldMatAt
--       dim base w k` — the exact `controlled_Rz` fold `scLadderAt_coherent` yields.  Gate-for-gate identical
--       (same controls, target, angles, order); the actual recycled object differs ONLY by the recycle
--       relabeling (`base+k ↦ 0`, `base+jc ↦ rec jc`) + recording tail.  ★ HONESTY CATCH surfaced by STEP 0: the
--       ladder angle MUST be read at the ABSOLUTE control wire `base+jc` (not the raw fold element) — the
--       `(base + ·)` inside the angle is load-bearing, stated explicitly.
--
--   R1' (recycle invariant, reuses R1 machinery): `recycledLadderStageRec_ctrl_reset[_right]` — wire `0` returns
--     to `|0⟩` after one stage (record-reset tail identical to `recycledStageRec`).
--   R2' (recording-stage factorization, reuses R2 machinery): `recycledLadderStageRec_factorization` — the whole
--     ladder stage factors the reused control OUT as `|0⟩⟨0|`, reduced factor RECORDS the bit onto `rec k`.
--
--   VERDICT: STEP 0 (the make-or-break gate) is CLOSED — the corrected `recycledLadderStageRec` reproduces
--   `scStageAt` at the phase-ladder level (count MATCHES `w(w−1)/2`; coherent core IS `crzFoldMatAt` gate-for-gate;
--   the per-stage action is the record-wire relabeling of `scStageAt`'s under `scCPhase_coherent_on_measfixed`).
--   R1'/R2' transfer the recording/factorization machinery to the ladder stage.  EXACT NEXT SUB-GOAL: R3'
--   (endianness — `recTupleEquiv`/`record_bits_are_leading`/`recTuple_is_leading` transfer UNCHANGED, same record
--   layout) then R4' (`R4PerTermMatch` over the corrected `recycledLadderCountdown`, now with matching phase
--   ladders, threaded by O1's factorization + R3' endianness + `scCPhase_coherent_on_measfixed`), then R5'
--   (compose with `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`).  R4' must be TRUE for the corrected object
--   — the phase-count/gate-for-gate match is what makes it provable (one-vs-many is gone).
#check @FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderPhaseCount_eq_countdown
#check @FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadder_eq_ladder_phaseCount
#check @FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_coherent
#check @FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recCrzFold_eq_crzFoldMatAt
#check @FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_ctrl_reset
#check @FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_factorization
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderPhaseCount_eq_countdown
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recCrzFold_eq_crzFoldMatAt
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_factorization

-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 110 — TRACK B, TWO-REGISTER LADDER: STEP-0' CLOSED (`RecycledTwoRegCapstone.lean`).  Trap 2 REMOVED.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   R109 fixed trap 1 (one-phase-per-stage → per-stage sub-fold ladder, count `w(w−1)/2`) but its
--   `recycledLadderCountdown (a+b)` is a SINGLE width-`(a+b)` `IQFT_{a+b}` ladder (`recycledLadderPhaseCount 4 =
--   6`), whereas the witness the EH weld needs — `SemiClassicalTwoRegIQFT.scTwoRegIQFT a b t =
--   Com.useq (scIQFTAt 0 a) (scIQFTAt a b)` — is TWO SEPARATE register IQFTs (`IQFT_a ⊗ IQFT_b`, NO cross-register
--   phases): `recycledLadderPhaseCount (a+b) = 6 ≠ countdownPhaseCount a + countdownPhaseCount b = 2` at a=b=2.
--   The single ladder carried `4` CROSS-register phase gates `scTwoRegIQFT` does NOT.  Round 110 builds the
--   THIRD, correct object — a TWO-REGISTER recycled ladder — and CLOSES STEP-0' (the object-correctness gate).
--
--   THE OBJECT: `recycledTwoRegLadderCountdown a b := Com.useq (block A) (block B)`, block A =
--   `RecycledLadderCapstone.recycledLadderCountdown` at width `a` (record wires `rec[0..a)`), block B at width `b`
--   (record wires `rec[a..a+b)`), both reusing control wire `0` (R1' resets `0` to `|0⟩` after block A).  Built
--   PURELY by reusing the R109 per-register recycled ladder at the two widths — no new stage machinery.
--
--   STEP 0' (b) — THE TWO-REGISTER PHASE-COUNT MATCH (trap 2, KILLED BY CONSTRUCTION, all kernel-clean):
--     • `recycledTwoRegLadderPhaseCount_eq_two_countdown` : the two-register count =
--       `countdownPhaseCount a + countdownPhaseCount b` (block A + block B), the EXACT count of `scTwoRegIQFT`
--       (one countdown per register).  NOT `countdownPhaseCount (a+b)`.  Proven from
--       `recycledLadderPhaseCount_eq_countdown` applied SEPARATELY at width `a` and `b`, added.
--     • `recycledTwoRegLadderPhaseCount_two_two = 2` and `recycledTwoReg_lt_singleLadder_phaseCount` :
--       `2 < recycledLadderPhaseCount 4 = 6` — the trap-2 gap made explicit (the two-register object is
--       correctly cheaper: it drops the `4` cross-register phases the single ladder had).
--
--   STEP 0' (c) — THE PER-BLOCK COHERENT-CORE CORRESPONDENCE TO `scTwoRegIQFT`, NO CROSS-REGISTER PHASE GATES:
--     • `twoReg_blockA_core_eq_scIQFTAt` : block A's coherent core (record wires at `0+jc`, target `0+k`, angle
--       `ladderAngleAt 0 k (0+jc)`) is LITERALLY `crzFoldMatAt dim 0 a k` — the EXACT `controlled_Rz` fold
--       `scIQFTAt 0 a`'s `scLadderAt_coherent` yields (controls `∈ [0+k+1, 0+a)`).  Via
--       `recCrzFold_eq_crzFoldMatAt` at `(base,w)=(0,a)`.
--     • `twoReg_blockB_core_eq_scIQFTAt` : block B's coherent core (record wires at `a+jc`, target `a+k`, angle
--       `ladderAngleAt a k (a+jc)`) is LITERALLY `crzFoldMatAt dim a b k` — the core `scIQFTAt a b` produces
--       (controls `∈ [a+k+1, a+b)`).  Via `recCrzFold_eq_crzFoldMatAt` at `(base,w)=(a,b)`.
--     • `twoReg_no_cross_register_phase` : block A's fold controls are ALL `< a` (register A), block B's ALL in
--       `[a+k+1, a+b) ⊆ [a, a+b)` (register B) — NO controlled_Rz gate crosses the `a` boundary.  Confirms the
--       two-register recycled ladder reproduces `scTwoRegIQFT`'s `IQFT_a ⊗ IQFT_b` two-separate-register
--       structure, NOT a single cross-register ladder.  (Non-vacuous: e.g. a=3,b=4,k=0 block B controls = {4,5,6}
--       all ≥ 3; block A controls = {1,2} all < 3.)
--
--   VERDICT: STEP 0' (the object-correctness gate) is CLOSED — the two-register recycled ladder's phase count
--   MATCHES `scTwoRegIQFT`'s (`countdownPhaseCount a + countdownPhaseCount b`, killing trap 2 by construction), and
--   its per-block coherent core IS `scIQFTAt 0 a`'s / `scIQFTAt a b`'s `crzFoldMatAt`, gate-for-gate, with the `a`
--   boundary uncrossed.  NO third structural surprise: the object reproduces `scTwoRegIQFT` per block.  EXACT NEXT
--   SUB-GOAL: PER-BLOCK R4' — for each block (base b0, width w0 ∈ {(0,a),(a,b)}), the block's RECORDED conditional
--   = `scIQFTAt b0 w0`'s, via the wire-relabeling {wire b0+k ↦ control 0, wire b0+jc ↦ rec (b0+jc)} + cross-dim
--   (R2' `recycledLadderStageRec_factorization`) + invariant carry (countdown highest-first ⇒ MeasFixed (rec jc)
--   for jc>k within the block) + `SemiClassicalQFTIQFTIdentify.scCPhase_coherent_on_measfixed` +
--   `RecycledOutcomeRecord.cnot_records_bit`; then TWO-BLOCK COMPOSE (disjoint record ranges, no cross-terms) ⇒
--   `R4PerTermMatch` (two-register) ⇒ `r4PerTermMatch_implies_bridge` ⇒ chain with
--   `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` for the FINAL Track-B capstone.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recycledTwoRegLadderPhaseCount_eq_two_countdown
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recycledTwoReg_lt_singleLadder_phaseCount
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_blockA_core_eq_scIQFTAt
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_blockB_core_eq_scIQFTAt
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_no_cross_register_phase
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recycledTwoRegLadderPhaseCount_eq_two_countdown
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_blockA_core_eq_scIQFTAt
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_blockB_core_eq_scIQFTAt

-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
-- ★★★ Round 111 — TRACK B, TWO-REGISTER LADDER: R4' HITS THE FIRST REAL RELABELING/CROSS-DIM WALL.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   R110 closed STEP-0' (object correctness: the two-register recycled ladder is the RIGHT unitary — matching
--   phase count + per-block core = `scIQFTAt`'s `crzFoldMatAt`, `a` boundary uncrossed).  R4' is the FIRST test of
--   the actual wire-RELABELING + cross-dimension correspondence — and it hits a GENUINE, VERIFIED obstruction, NOT
--   a discharge.  (`RecycledTwoRegCapstone.lean` §R4', both walls kernel-clean.)
--
--   ── TARGET 1 (per-block wire relabeling) — PROVEN IMPOSSIBLE AS A WIRE PERMUTATION ──
--   `RecycledLadderCapstone.recCrzFold_eq_crzFoldMatAt base w k` is a SAME-DIM matrix identity at the FULL-WIDTH
--   layout: controls the ABSOLUTE wires `base+jc`, target the ABSOLUTE wire `base+k`.  Target 1 asks to transport
--   it to the RECYCLED layout {`base+k ↦ 0` (reused control), `base+jc ↦ rec(base+jc)` (record wire)} as a GENUINE
--   wire-permutation conjugation.  ⚠️ NO SUCH PERMUTATION EXISTS: the recycled ladder countdown targets the SAME
--   reused wire `0` at EVERY stage `k`, so a transport map `π` would need `π (base+k) = 0` for all `k < w`; for a
--   block of width `w ≥ 2` (block A, base 0) this forces `π 0 = π 1 = 0` — NOT injective, no permutation matrix
--   realises it.  `target1_transport_map_not_injective` PROVES this (kernel-clean).  The RECYCLE (one reused wire
--   as every stage's target) IS the non-injectivity.  So `recCrzFold rec 0 …` (target `0`) is a genuinely
--   DIFFERENT matrix from `crzFoldMatAt dim base w k` (target `base+k`) for `base+k ≠ 0` — the transport asked for
--   is not merely unproven, it does not exist.  `blockA_core_fullwidth_only` re-exports the witness's exact
--   full-width-only hypothesis shape, pinning the layout mismatch at the type level.
--
--   ── TARGET 2 (cross-dim recording match) — THE SECOND, DEEPER WALL, PRECISELY NAMED ──
--   The correct route is NOT a wire permutation but a per-stage `MeasFixed` DEFERRAL at the BORN-DIAGONAL level
--   (what `recycledLadderStageRec_coherent` was built for) + a CROSS-DIMENSION O1+O2 bridge: recycled circuit on
--   `1+(a+b)+T` (ONE reused control `0` + `a+b` record wires + `T` targets) vs `scTwoRegIQFT a b T` on `(a+b)+T`
--   (`a+b` DISTINCT controls).  `R4PerTermMatch` for the LADDER object needs (i) a full-FOLD factorization tracing
--   out wire `0` (ladder analog of R2's `recycledIterMeasRec_factorization` — NOT built; only the single-stage
--   `recycledLadderStageRec_factorization` exists), (ii) an `h2fold`-style diagonal induction over the recycled
--   ladder countdown (ladder analog of `SemiClassicalTwoRegIQFT.h2foldAt` — NOT built; only per-stage
--   `recycledLadderStageRec_coherent`), (iii) the O2 endianness `record_bits_are_leading`/`recTuple_is_leading`
--   wired to the LADDER dynamics (they exist for `recycledIterMeasRec`, NOT the ladder).  NONE is dischargeable by
--   transporting `recCrzFold_eq_crzFoldMatAt` (Target 1's impossible move).
--
--   VERDICT: R4' is the FIRST real relabeling/cross-dim wall.  Per the honesty rule we did NOT assert the
--   relabeling / cast across dims / diagonal-compose / weaken `R4PerTermMatch` / re-introduce O3.  Landed the
--   VERIFIED impossibility (`target1_transport_map_not_injective`) + the layout-mismatch pin
--   (`blockA_core_fullwidth_only`), both #verify_clean, axioms ⊆ {propext, Quot.sound, Classical.choice}.  The
--   honest next round is a fresh `h2fold`-analog + R2-fold-analog over the recycled LADDER, across the
--   `1+(a+b)+T` vs `(a+b)+T` dimension gap — NOT a discharge of the present objects.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.target1_transport_map_not_injective
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.blockA_core_fullwidth_only
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.target1_transport_map_not_injective
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.blockA_core_fullwidth_only

-- ★★★ Round 112 — TRACK B, TWO-REGISTER LADDER, THE REAL ROUTE (R4'): TARGETS 1–2 LANDED, TARGET-3 WALL EXACT.
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   R111 correctly proved the WIRE-PERMUTATION transport IMPOSSIBLE (`target1_transport_map_not_injective`).  R112
--   takes THE CORRECT ROUTE — the Born-DIAGONAL deferral fold + a cross-dimension O1+O2 bridge (the analog of the
--   SUCCESSFUL full-width Rounds 1–5 over the recycled ladder), NOT a permutation.  (`RecycledTwoRegCapstone.lean`
--   §§R4'-T1/T2/T3, all #verify_clean, axioms ⊆ {propext, Quot.sound, Classical.choice}; no sorry/native_decide.)
--
--   ── TARGET 1 (LADDER FULL-FOLD FACTORIZATION, R2'-analog) — LANDED ──
--   `recycledTwoRegLadderCountdown_factorization` : the WHOLE two-register recycled ladder circuit's density
--   = `kronSq proj0 (ptraceFirst 1 t (…))` — the reused control wire `0` factors OUT as a clean `|0⟩⟨0|` product,
--   the joint `(a+b)`-bit outcome KEPT on the `a+b` record wires (trailing block, NOT traced out).  Threading:
--   block B is the OUTER circuit; its countdown's last-executed stage `stage 0` resets wire `0` for ANY input
--   (`recycledLadderCountdown_ctrl_reset[_right]`, new induction over the countdown recursion — the OUTERMOST
--   c_eval stage is `stage 0`), so the whole output is ctrl-`0`-supported ⇒ O1's `ctrl0_supported_kronSq_proj0`
--   factors it.  Requires `b ≥ 1` (block B has a resetting stage); block A is inner, need not reset.  This is the
--   ladder analog of R2's `recycledIterMeasRec_factorization` R111 named NOT-built.  `recycledTwoReg_record_marginal_wellDefined`
--   cleans the reduced record-marginal via `ptraceFirst_kronSq`.
--
--   ── TARGET 2 (h2fold-ANALOG per-stage COHERENT-RECORD deferral, both blocks) — LANDED (per-stage half) ──
--   `twoReg_blockA_stage_coherent` / `twoReg_blockB_stage_coherent` : under `MeasFixed` on the already-recorded
--   higher record wires, ONE recycled ladder stage (block A width `a`, block B width `b`) acts as the COHERENT
--   record-wire ladder `recCrzFold rec 0 (ang k)` conjugation (target the REUSED wire `0`, controls the RECORD
--   wires) fed to the recording measurement — direct `recycledLadderStageRec_coherent`.  ★ THE UN-FAKEABLE
--   DIVERGENCE: the recycled coherent core targets wire `0` and controls `rec jc`; `scStageAt`'s targets `base+k`
--   and controls `base+jc`.  `recCrzFold_eq_crzFoldMatAt` equates them ONLY under the full-width placement — NOT
--   the recycled `(tgt 0, controls rec jc)` layout (`target1_transport_map_not_injective`).  So Target 2's
--   per-stage diagonal is genuinely RECORD-wire (target `0`); its identification with `scStageAt`'s full-width
--   core IS the cross-dimension content = Target 3.
--
--   ── TARGET 3 (THE CROSS-DIMENSION BRIDGE — THE GENUINE CRUX) — ATTEMPTED DIRECTLY, EXACT WALL CHARACTERIZED ──
--   `CrossDimPerTerm` (Prop) is the well-typed `R4PerTermMatch`-shaped goal for the LADDER object: for every
--   `(o,y)`, the recycled RECORD-marginal diagonal (Target 1's `ptraceFirst 1 ((a+b)+T) (…)`, reused control
--   traced out) = `scTwoRegIQFT`'s CONTROL-marginal diagonal at the SAME `partial_meas_index` slot `o·2^T+y`
--   (both index `Square ((a+b)+T)`, NO cast — the post-trace dim is SHARED).  ⚠️ THE GENUINE WALL, attempted and
--   pasted (see the round report goal state): after T1+T2 the LHS is the record-marginal of a coherent circuit
--   that REUSES wire `0` SEQUENTIALLY-IN-TIME across all `a+b` stages (scattering each output onto a record wire
--   via the recording CNOT); the RHS `scTwoRegIQFT` = `IQFT_a ⊗ IQFT_b` on `a+b` DISTINCT wires
--   SIMULTANEOUSLY-IN-SPACE.  These coherent unitaries are on DIFFERENT dims (`1+((a+b)+T)` vs `(a+b)+T`,
--   `crossDim_strictly_cross_dimension`) and NOT related by any permutation/conjugation/cast; the record-marginals
--   coincide ONLY because the semi-classical MEASUREMENT structure makes the reuse faithful, but establishing that
--   requires a PER-STAGE PHASE-TRANSFER argument (each recorded bit's classical feed-forward on the reused wire
--   reproduces the full-width wire-`base+k` accumulated phase) threaded through the `a+b`-stage h2fold induction +
--   O2 endianness `recTuple_is_leading` — NOT dischargeable by any existing lemma.  Two honest catches, both
--   theorem-shaped: `crossDim_strictly_cross_dimension` (irreducibly cross-dim: `1+((a+b)+T) ≠ (a+b)+T`) and
--   `crossDim_inputs_must_be_related` (the general per-term identity with INDEPENDENT `τ`,`σ_full` is FALSE — the
--   LHS is `σ_full`-independent, so it carries an un-droppable input-relation side-condition: `σ_full` must be the
--   `(a+b)+T`-image of `τ`).  Per the honesty rule we did NOT assert the relabeling / cast / diagonal-compose /
--   weaken `R4PerTermMatch` / re-introduce O3 — the cross-dim per-stage phase-transfer is the honest next build.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recycledTwoRegLadderCountdown_factorization
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recycledTwoReg_record_marginal_wellDefined
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_blockA_stage_coherent
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_blockB_stage_coherent
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.CrossDimPerTerm
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_strictly_cross_dimension
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_inputs_must_be_related
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recycledTwoRegLadderCountdown_factorization
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.twoReg_blockA_stage_coherent
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_inputs_must_be_related

-- ★★★ Round 113 — TRACK B, TWO-REGISTER LADDER, THE T3 DE-RISK: `fresh_record_measFixed` LANDED (T3 DE-RISKED).
-- ════════════════════════════════════════════════════════════════════════════════════════════════════════════
--   A 4-agent adversarial assessment verified T3 is FEASIBLE-but-unbuilt (`CrossDimPerTerm` TRUE for the
--   correctly-instantiated statement; R111/R112's "wall" lemmas are NON-obstructions).  R113 builds the ONE
--   genuinely-new lemma that de-risks the whole T3 build BEFORE the full induction.  (`RecycledTwoRegCapstone.lean`
--   §R4'-T3-DERISK + §R4'-T2-WELLFORMED, all #verify_clean, axioms ⊆ {propext, Quot.sound, Classical.choice}.)
--
--   ── TARGET 1 (THE DE-RISK) — `fresh_record_measFixed` : LANDED #verify_clean ──
--   After the recording gate `Com.meas 0 (recordResetBody 0 (rec k)) cskip` runs on an input whose record wire is
--   fresh / already-measured (`MeasFixed (rec k) σ`), the RECORD wire `rec k` is DIAGONAL on the output
--   (`MeasFixed (rec k)`).  This is NEW because `rec k` gets a CNOT-COPY of the collapsed control bit (not a direct
--   measurement), so the template `measFixed_of_measure` does NOT apply.  Proven by the SAME branch-decomposition
--   style as `record_reset_factorization`: `c_eval_meas` splits the `ctrl=1`/`ctrl=0` branches; on the `ctrl=1`
--   branch the control wire `0` is a DEFINITE classical bit (projector structure of `Com.meas`), so
--   `CNOT 0 (rec k)` acts as a plain bit-flip `X (rec k)` (`cnot_eq_X_on_true`, basis action) which PRESERVES
--   `MeasFixed (rec k)` (`measFixed_X_self` — X swaps the two projector branches, measure sums both); the `ctrl=0`
--   branch is `proj 0 false`-conjugation preserving it (`measFixed_proj0_conj`); `measFixed_add` combines.
--   ★ WATCH-POINT RESOLVED (the assessment's ONE flagged residual risk did NOT materialize): the feared
--   `ptraceFirst` re-indexing (`rec k` at wire `1+j` pre-trace vs `j` post-trace) does NOT arise — the WHOLE
--   argument runs at the FULL `dim`-qubit density level via `MeasFixed`, with NO partial trace taken.  The honest
--   hypothesis `MeasFixed (rec k) σ` on the INPUT is required (a superposed `rec k` would make the branch-1 CNOT
--   write a COHERENT `rec k`) — exactly the invariant the h2fold-analog induction carries.
--   `fresh_record_stage_measFixed` lifts it to the whole `recycledLadderStageRec` output (given the ladder-prefix
--   density is `MeasFixed (rec k)` — the ladder controls `rec jc` (jc>k), target wire 0, never touch `rec k`).
--   ⇒ T3 DE-RISKED.  Remaining assembly (~2-3 rounds): the MeasFixed-carry through the ladder+H prefix + the
--   a+b-stage h2fold induction instantiating `h2foldAt_aux` + two-block compose + O2 re-wire + bit-reversal recon.
--
--   ── TARGET 2 (SETUP only — the tightened `CrossDimPerTerm`, NOT proven) ──
--   The loose goal (renamed `CrossDimPerTermLoose`, kept only to witness FALSITY via `crossDim_inputs_must_be_related`)
--   quantified over abstract `recA/recB/angA/angB/τ/σ_full` with NO wellformedness, so garbage inputs make it FALSE.
--   The TIGHTENED `CrossDimPerTerm` adds the ≥4 missing hypotheses: (i) record-wire injectivity/disjointness +
--   (iii) angle-schedule binding to `ladderAngleAt` — bundled in `CrossDimWF`; (ii) stage-ordering (structural in
--   `recycledLadderCountdown`'s countdown recursion); (iv) the σ_full↔τ INPUT RELATION as an explicit `hinput`.
--
--   ── TARGET 3 (DOCUMENTED, not built — the BIT-REVERSAL gap, recorded in `CrossDimPerTerm`'s docstring) ──
--   `scTwoRegIQFT = (scIQFTAt 0 a);(scIQFTAt a b)`, and EACH `scIQFTAt dim base w` applies a bit-reversal SWAP
--   cascade `map_qubits (·+base) (bit_reversal_swaps w)` COHERENTLY AT THE FRONT (SemiClassicalTwoRegIQFT ~:119),
--   which `scIQFTAt_diag` (~:630) ABSORBS into the input density at the front.  The recycled LADDER countdown has
--   NO bit-reversal.  So `hinput` (iv) MUST carry the TWO per-register bit-reversals (`bit_reversal_swaps a` on
--   `[0,a)`, `bit_reversal_swaps b` on `[a,a+b)`) pre-applied to `τ` — absorbed the way `scIQFTAt_diag` absorbs
--   its single bit-reversal.  Encoded EXACTLY in `CrossDimPerTerm`'s `hinput` field.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.fresh_record_measFixed
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.fresh_record_stage_measFixed
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.cnot_eq_X_on_true
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_X_self
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.CrossDimWF
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.CrossDimPerTerm
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.fresh_record_measFixed
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.fresh_record_stage_measFixed
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.cnot_eq_X_on_true

-- ★★★ Round 114 — TRACK B, ASSEMBLY ROUND 1 (THE HEART): the INVARIANT CARRY (T1) + the a+b-stage h2fold
--   DIAGONAL INDUCTION (T2) LANDED.  Building on R113's T3 de-risk (`fresh_record_measFixed` /
--   `fresh_record_stage_measFixed`), this round closes the core of the remaining recycled-ladder assembly:
--   the per-stage invariant CARRY + the full h2fold-analog density induction.  All #verify_clean, kernel-clean
--   (axioms ⊆ {propext, Quot.sound, Classical.choice}); NO wire-permutation / unitary-conjugation route.
--
--   ── TARGET 1 (THE INVARIANT CARRY) — `recStageRec_carries_measFixed` : LANDED #verify_clean ──
--   A HIGHER already-recorded record wire `recj` survives a LATER recycled ladder stage `k`
--   (`recycledLadderStageRec w k ang rec`): given `MeasFixed recj σ` (recj ≠ 0, recj ≠ rec k, rec k the wire
--   this stage writes), the stage LEAVES `recj` diagonal.  The recycled-ladder analog of
--   `SemiClassicalTwoRegIQFT.scStageAt_carries_measFixed`, but the stage additionally RECORDS to the disjoint
--   wire `rec k ≠ recj`.  The carry runs through THREE disjoint-wire pieces, each #verify_clean:
--     • `measFixed_recFold_other` — recj survives the recycled ladder FOLD `recycledLadderFold` (a fold of
--       `scCPhase (rec jc) 0`).  KEY: `measFixed_scCPhase_target_other` needs ONLY `recj ≠ 0` (the phase target),
--       NOT `recj ≠ rec jc` — via `semiClassical_measurement_deferral` (scCPhase = controlled_Rz ; measure), the
--       diagonal controlled_Rz commutes with proj recj (recj ≠ 0 = target) and `measure rec jc` preserves recj
--       by `measFixed_measure_other` (recj ≠ rec jc) OR `measFixed_of_measure` IDEMPOTENCE (recj = rec jc, a fold
--       control that IS the tracked wire re-measures a measured wire, a no-op).  This last case is why the carry
--       works even when recj is itself a higher ladder control.
--     • `measFixed_H_other` — recj survives `H 0` (disjoint, `proj_comm_H_disjoint`).
--     • `measFixed_recordMeas_other` — recj survives the recording measurement `meas 0 (recordResetBody 0 (rec k))
--       cskip` when recj ≠ 0 AND recj ≠ rec k (the recording writes a DISJOINT wire); via `measFixed_projW_conj`
--       (the arbitrary-wire generalisation of `measFixed_proj0_conj`) + `measFixed_conj` for the CNOT/X leaves.
--   `recCountdown_carries_measFixed` lifts this over the WHOLE block countdown (a disjoint wire survives all
--   stages) — consumed to carry block-B record wires through block A's countdown.
--
--   ── TARGET 2 (THE HEART) — the a+b-stage h2fold DIAGONAL INDUCTION : LANDED #verify_clean ──
--   `recH2Fold` (single register) / `recTwoReg_h2fold` (two register) : the recycled ladder countdown's density
--   EQUALS the COHERENT record-wire ladder countdown `recCohCountdown` — the same countdown with each stage's
--   `recycledLadderFold` (real scCPhase measurements) replaced by its COHERENT matrix conjugation
--   `recCrzFold rec 0 (ang k)` (target the REUSED wire 0, controls the record wires), the recording measurements
--   KEPT verbatim.  Instantiates the PROVEN `SemiClassicalTwoRegIQFT.h2foldAt_aux` skeleton over the recycled
--   ladder (`recH2Fold_aux`, the invariant-carrying induction on the countdown index): at each stage the coherent
--   step is `recStageRec_eq_cohStage` (= T2's `twoReg_blockA/B_stage_coherent` / `recycledLadderStageRec_coherent`
--   repackaged), the invariant is CARRIED by TARGET 1 (higher record wires) and re-established on the freshly
--   recorded wire by R113's `fresh_record_stage_measFixed`.  ★ STRONGER than `h2foldAt_aux`'s diagonal-only: this
--   is a FULL density equality (the ladder coherent-ization is an exact M ρ M† rewrite under MeasFixed; the
--   recording measurements are the semi-classical structure, not decoherence to discard).  HONEST input: the
--   record ancillas start MeasFixed (`∀ jj < w, MeasFixed (rec jj) σ` — the fresh-|0⟩ record register, physically
--   standard).  `recTwoReg_h2fold` applies it to BOTH blocks (block B on block A's output; block-B wires — DISJOINT
--   from block A — survive block A's countdown via `recCountdown_carries_measFixed`).
--
--   ── NEXT SUB-GOAL (Target-3 round, precisely set up) ──  The T2 endpoint `recTwoReg_h2fold` rewrites the LHS
--   of `CrossDimPerTerm` (`c_eval (recycledTwoRegLadderCountdown …) (kronSq proj0 τ)`) into the coherent record-wire
--   form `recCohCountdown b … (recCohCountdown a … (kronSq proj0 τ))`.  What remains is the TARGET-3 cross-dimension
--   bridge: (a) push the coherent record-wire form's record marginal (Target 1's `ptraceFirst 1 ((a+b)+T)`, reused
--   control traced out) to the full-width `scTwoRegIQFT` control marginal at the same `partial_meas_index` slot,
--   (b) the O2 record→control endianness re-wire (`recTuple_is_leading`), (c) the TWO per-register bit-reversal
--   reconciliation the σ_full↔τ input relation `hinput` carries (documented in `CrossDimPerTerm`'s docstring).
--   The h2fold (T2) has now supplied the coherent LHS the bridge reads; the compose/O2/bit-reversal is the honest
--   next round.  All rests on EHNoWrap + ideal-QFT (paper's own assumptions), as the rest of the GE2021 track.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recStageRec_carries_measFixed
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_recFold_other
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_recordMeas_other
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_scCPhase_target_other
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recCountdown_carries_measFixed
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recStageRec_eq_cohStage
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recH2Fold
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recTwoReg_h2fold
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recStageRec_carries_measFixed
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recH2Fold
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recTwoReg_h2fold

-- ★★★ TRACK B, TWO-REGISTER LADDER — TARGET 3, STEP B (the ACTUAL cross-dimension build), REDUCED to ONE crux.
--   ── STEP A (fresh-record hyp added to `CrossDimPerTerm`) ──  The tightened `CrossDimPerTerm` now carries the
--   honest fresh-record ancilla hypotheses `hfreshA`/`hfreshB` (`∀ jj < a/b, MeasFixed (recA/recB jj) (kronSq
--   proj0 τ)` — the a+b record wires start |0⟩, the physically-standard fresh-ancilla input), the exact premises
--   `recTwoReg_h2fold`'s `hmfA`/`hmfB` need.  (`RecycledTwoRegCapstone.lean` §R4'-T3.)
--
--   ── STEP B.1 (LHS h2fold rewrite) : LANDED #verify_clean ──  `crossDim_lhs_eq_recCohCountdown_marginal` — the
--   recycled two-register ladder's RECORD-marginal (`ptraceFirst 1 ((a+b)+T)` of the from-|0…0⟩ circuit) EQUALS
--   the record-marginal of the coherent record-wire form `recCohCountdown b … (recCohCountdown a … (kronSq proj0
--   τ))`.  A real rewrite via `recTwoReg_h2fold` (Target 2) under `CrossDimWF` + the fresh-record inputs — NO fiat.
--
--   ── STEP B.2 (RHS coherent-ization) : LANDED #verify_clean ──  `crossDim_rhs_eq_coherentU_diag` — the full-width
--   `scTwoRegIQFT` control-marginal diagonal EQUALS the diagonal of the single coherent unitary conjugation
--   `embedU (coherentTwoRegU a b T) = IQFT_b ; IQFT_a` (UNCONDITIONAL via `SemiClassicalTwoRegIQFT`'s already-proven
--   join `scTwoRegIQFT_join_coherentU`, no deferral obligation).  Strips the semi-classical measure/feed-forward
--   off the full-width side, leaving a bare coherent QFT diagonal.
--
--   ── STEP B.3 (the residual crux, NAMED) + FULL REDUCTION : LANDED #verify_clean ──  `crossDim_of_recordMarginalCrux`
--   PROVES `CrossDimPerTerm` from the SINGLE named obligation `CrossDimRecordMarginalCrux` (the per-(o,y) diagonal
--   identity: `recCohCountdown` record-marginal = coherent `coherentTwoRegU` diagonal at the same `partial_meas_index`
--   slot), with B.1 + B.2 discharged inside as real rewrites (only `0<a`/`0<b` added).  So the WHOLE T3 bridge is now
--   MECHANICALLY EQUIVALENT to `CrossDimRecordMarginalCrux` — nothing else remains.
--
--   ── EMPIRICAL ASSESSMENT (hit while building, not reasoned a priori) : the residual crux is a LARGE cross-LAYOUT
--   build, NOT a moderate finish ──  Peeling the outermost register-B stage of `recCohCountdown` (done in Lean)
--   exposes a per-stage recording MEASUREMENT `Com.meas 0 (recordResetBody 0 (recB k)) cskip` applied to the
--   coherent-core conjugation, wrapped in the remaining inner countdown; the RHS `embedU (coherentTwoRegU)` is a
--   SINGLE fused coherent unitary with NO per-stage measurement / NO reused wire, so the peel does NOT expose a
--   matching RHS factor to align against.  Closing `CrossDimRecordMarginalCrux` requires a fresh `h2foldAt`-scale
--   PHASE-TRANSFER induction over the a+b stages tracking, per stage, that the recorded-bit conditional distribution
--   on the record wires equals the coherent amplitude on the corresponding full-width control wire (through the
--   measurement collapse + feed-forward), threaded by the O2 record→control endianness (`recTuple_is_leading`) and
--   the two per-register bit-reversals `hinput` carries.  This is a genuine record-wire-layout ⟷ distinct-wire-layout
--   build (consistent with `target1_transport_map_not_injective`), NOT a same-dim rewrite / diagonal-compose / cast.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_lhs_eq_recCohCountdown_marginal
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_rhs_eq_coherentU_diag
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.CrossDimRecordMarginalCrux
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_of_recordMarginalCrux
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_lhs_eq_recCohCountdown_marginal
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_rhs_eq_coherentU_diag
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDim_of_recordMarginalCrux

-- ★★★ Round 111 — TRACK B, TWO-REGISTER LADDER: THE SINGLE-REGISTER ENGINE (the two-register crux =
--   this instantiated TWICE + the ALREADY-PROVEN coherent register-A-past-B join `scTwoRegIQFT_join_coherentU`,
--   `coherentTwoRegU = U_B ; U_A`).  (`RecycledTwoRegCapstone.lean` §R4'-T3-SINGLE.)
--
--   ── `coherentSingleRegU` : BUILT this round (did NOT pre-exist) ──  The single-register coherent inverse-QFT
--   `map_qubits (0+·) (IQFT a)` on `a+T` wires — EXACTLY the register-A factor `U_A` of
--   `SemiClassicalTwoRegIQFT.coherentTwoRegU`.  So the two-register RHS `embedU (U_B ; U_A)` factors into the two
--   single-register `embedU coherentSingleRegU` diagonals composed by the coherent join.
--
--   ── `CrossDimRecordMarginalCruxSingle` : the SINGLE-register record-marginal crux (well-typed def) ──  reused
--   control `0` traced out (`ptraceFirst 1 (a+T)`) of `recCohCountdown a angA recA a (kronSq proj0 τ_a)` = the
--   `coherentSingleRegU a T` diagonal on `σ_a`, at the same `partial_meas_index` slot.
--
--   ── LANDED #verify_clean this round (5 theorems, kernel-clean, axioms ⊆ {propext,Classical.choice,Quot.sound}) ──
--   • `recCohCountdown_ctrl_reset` / `_ctrl_reset_right` — the coherent record-wire countdown's OUTERMOST
--     (last-applied) stage-`0` recording reset returns wire `0` to `|0⟩` (needs ONLY `rec 0` in range, so it
--     discharges from `CrossDimWF`'s `recA 0` range at `0 < a`).
--   • `recCohCountdown_factorization` (O1 for `recCohCountdown`) — the coherent countdown factors the reused
--     control `0` OUT as a clean `kronSq proj0 (ptraceFirst 1 (a+T) …)` product.
--   • `crossDimSingle_rhs_eq_scIQFTAt` (RHS bridge) — `scIQFTAt_diag 0 a` strips the coherent-IQFT overhead off
--     the RHS: `embedU (coherentSingleRegU a T)` diagonal on `σ_a` = the DISTINCT-wire semi-classical countdown
--     `scIQFTAt (a+T) 0 a` diagonal on the SAME `σ_a` (UNCONDITIONAL, already-proven `scIQFTAt_diag`).
--   • `crossDimSingle_of_recMarginalIdentity` (FULL REDUCTION) — `CrossDimRecordMarginalCruxSingle` is PROVEN from
--     the SINGLE named residual `RecMarginalIdentitySingle` (the record↔distinct marginal identity), with the RHS
--     bridge discharged inside as a real rewrite.  So the SINGLE engine is MECHANICALLY EQUIVALENT to
--     `RecMarginalIdentitySingle`.
--
--   ── THE RESIDUAL, NAMED (`RecMarginalIdentitySingle`) : the genuine cross-LAYOUT phase-transfer ──  record-wire
--   coherent countdown `recCohCountdown` (target the REUSED wire `0`, controls the RECORD wires, scattering each
--   stage's bit onto `rec k`) marginal = DISTINCT-wire semi-classical countdown `semiClassicalCountdownAt` (target
--   `base+k`, controls `base+jc`) diagonal.  SAME stage shape, DIFFERENT wire layout (reused-in-time vs a distinct
--   wires in space), NOT related by any wire permutation (`target1_transport_map_not_injective`); coincide via the
--   recorded-bit ↔ control-amplitude correspondence threaded through the a-stage induction + O2 endianness
--   (`recTuple_is_leading`).  VERIFIED (probe) that the O1 factorization alone LOOPS BACK to this named residual —
--   confirming it is the irreducible crux, the honest round-3+ build.  ROUND-2 TARGET: assemble the two-register
--   `CrossDimRecordMarginalCrux` from (this at base 0) + (this offset to base `a`) + the join.
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.coherentSingleRegU
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.CrossDimRecordMarginalCruxSingle
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.RecMarginalIdentitySingle
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recCohCountdown_factorization
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDimSingle_rhs_eq_scIQFTAt
#check @FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDimSingle_of_recMarginalIdentity
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.recCohCountdown_factorization
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDimSingle_rhs_eq_scIQFTAt
#print axioms FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.crossDimSingle_of_recMarginalIdentity
end FormalRV.Audit.GidneyEkera2021.SemanticLedger
