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
import FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared
import FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld
import FormalRV.Audit.GidneyEkera2021.EkeraHastad
import FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex
import FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal
import FormalRV.Audit.GidneyEkera2021.EHSelectedCosetOffBad
import FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad
import FormalRV.Audit.GidneyEkera2021.EHFoldComposition
import FormalRV.Audit.GidneyEkera2021.EHMulStep
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess
import FormalRV.Audit.GidneyEkera2021.EHPartialWindow
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt
import FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
import FormalRV.Audit.GidneyEkera2021.EHMulFootprint
import FormalRV.Audit.GidneyEkera2021.EHMulPass
import FormalRV.Audit.GidneyEkera2021.EHMulInPlace
import FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
import FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.EHMulSuccess
import FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
import FormalRV.Audit.GidneyEkera2021.WirePermSwapNetwork
import FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep
import FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit
import FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep
import FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
import FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
import FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone
import FormalRV.Audit.GidneyEkera2021.EHLookupAddCosetBridge
import FormalRV.Audit.GidneyEkera2021.ExpWindowPassModN
import FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
import FormalRV.Shor.SelectedCosetDataRefute

namespace FormalRV.Audit.GidneyEkera2021.SemanticLedger

-- ── TIER 1: order-finding coset/runway closure on the reversible physRunwayOracle ──
#check @FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.gidney_inplace_coset_factoring_succeeds_circuit_prepared
#print axioms FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.gidney_inplace_coset_factoring_succeeds_circuit_prepared

-- ── TIER 2: resource weld on the SINGLE measured count-optimal gate (NOT the stacked figure) ──
#check @FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound
#print axioms FormalRV.Audit.GidneyEkera2021.ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound

-- ── TIER 3: EH per-run (on the ehProb FORMULA, modulo twoRegOracleState) + amplified (conditional) ──
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_per_run
#print axioms FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_per_run
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastad.ge2021_ekera_hastad_amplified

-- ── TIER 3A: FLAT full-footprint EH no-wrap composed-circuit per-run ≥ 1/8 (PROVEN, no-wrap-conditional) ──
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.ehComposedCircuit_per_run_ge_eighth_of_noWrap
#print axioms FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.ehComposedCircuit_per_run_ge_eighth_of_noWrap
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.GroupDominatesEhProb_of_noWrap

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
#check @FormalRV.Audit.GidneyEkera2021.WirePermSwapNetwork.wirePermSwapGate_uc_eval
#check @FormalRV.Audit.GidneyEkera2021.WirePermSwapNetwork.wirePermSwapGate_uc_eval_f_to_vec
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

end FormalRV.Audit.GidneyEkera2021.SemanticLedger
