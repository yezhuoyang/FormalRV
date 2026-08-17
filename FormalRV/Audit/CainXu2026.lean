/-
================================================================================
  AUDIT — cain-xu-2026, RSA-2048 on a lifted-product qLDPC stack (arXiv:2603.28627)
================================================================================
  Per-paper audit folder, uniform structure (Hardware · SystemZones · L1_Algorithm ·
  L2_Arithmetic · L3_PPM · L4_Code · Verifier · Codegen).  Every file lives in ONE
  flat namespace `FormalRV.Audit.CainXu2026`.  See `CainXu2026/README.md` for the
  headline claim, the settings to check, our approach, and the per-layer ledger +
  the named GAPs.

  Verify the whole paper:  `lake build FormalRV.Audit.CainXu2026`
-/
import FormalRV.Audit.CainXu2026.Hardware
import FormalRV.Audit.CainXu2026.SystemZones
import FormalRV.Audit.CainXu2026.L1_Algorithm
import FormalRV.Audit.CainXu2026.L2_Arithmetic
import FormalRV.Audit.CainXu2026.L2_ArithmeticFaithful
import FormalRV.Audit.CainXu2026.L3_PPM
import FormalRV.Audit.CainXu2026.L4_Code
import FormalRV.Audit.CainXu2026.LPNeutralAtomLedger
import FormalRV.Audit.CainXu2026.VanillaShorLPEndToEnd
import FormalRV.Audit.CainXu2026.VanillaShorOnLP15
import FormalRV.Audit.CainXu2026.VanillaShorOnLP15Parallel
import FormalRV.Audit.CainXu2026.TwoToffoliOnLP
import FormalRV.Audit.CainXu2026.ParallelToffoliGeneric
import FormalRV.Audit.CainXu2026.VanillaShorLP15Corrected
import FormalRV.Audit.CainXu2026.VanillaShorLP15Encoding
import FormalRV.Audit.CainXu2026.EndToEndQPE
import FormalRV.Audit.CainXu2026.LogicalCircuitCorrectness
import FormalRV.Audit.CainXu2026.GidneyMeasuredCapstone
-- The CONCRETE routed QPE-controlled measured Gidney stage `cainxuGidneyRoutedStageAt` (EGate.toCom of
-- GidneyRoutedStage.routedStageAt) + the NAMED measured-QPE factoring transport for it at the
-- controlled cGcAnc width (cainxu_gidney_routed_named_measuredQPE_of_output_eq): probability over the
-- concrete routed named object ≥ κ/(log₂N)⁴ ∧ a factor, MODULO exactly the output-state eq h_output.
-- ModMulImpl from the reversible cGcRevFamily (no free oracle). NOT type A (h_output undischarged).
import FormalRV.Audit.CainXu2026.GidneyRoutedStageWiring
-- The Cain/Xu PHYSICAL routed stage wrapper `cainxuGidneyRoutedStageAtPhys` (the genuine Com-level
-- physical circuit routedStageAtPhys at the physical width cainxuGidneyRoutedPhysDim, NEVER EGate.toCom)
-- + its off-diagonal density semantics = the exact syntactic EGate.applyNat (routedStageAt …) at the
-- Cain/Xu power/inverse args (cross-branch coherent), and the per-support-pair form of the measured-QPE
-- per-stage transport obligation at the physical width (the anc-generic transport accepts anc :=
-- cGcPhysAnc; superposition lift + RHS match + width re-instantiation are the documented open pieces).
import FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysWiring
-- Helper A / G2: the physical routed Cain/Xu stage's off-diagonal density action EQUALS reversibleStageAt
-- (over cGcRevFamilyPhys) on encoded-work basis pairs, at physical width — unconditional, cross-branch,
-- never EGate.toCom.  Builds the reversible-stage basis action (ReversibleStagePhys) to match the routed
-- physical stage; the remaining wall to h_stage is G1 (the QPE-prefix support decomposition).
import FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysReversible
-- G1 CORE: the per-phase-branch work-register evolution of the reversible controlled-power ladder,
-- CONSTRUCTED (not assumed) by induction reusing helper A: `controlled_powers_evolves_encoded_branch`
-- maps a phase-e / encoded-1 branch to `cGcEncodedState (prefixResiduePhys a N m j e)` (< N), phase
-- register untouched.  Layout bridge confirmed COINCIDENT (abstract Shor_initial_state work =
-- windowed cGcEncodedState 1).  Remaining G1: the npar_H uniform-sum assembly + linearity lift to ρ_j.
import FormalRV.Audit.CainXu2026.QPEPrefixSupportPhys
-- The FAITHFUL literal-T count of the EXACT final physical circuit (the SAME named object as the
-- semantic capstone `cainxu_gidney_routed_phys_named_measuredQPE`): instantiation-only application of
-- the SHARED `FormalRV.Resource.comTGateCount` + Shor-layer reduction — `comTGateCount (…named circuit…)
-- = (∑_{j<m} comTGateCount (stage j)) + tGateCount (QFTinv m)` (QFT rotation-T retained, not dropped;
-- npar_H = 0), plus the prep-wrapped total (`shorInitPrep` adds 0 T).  NON-vacuous (each CCX = 7 T),
-- native BaseCom (never EGate.toffoli); per-stage integer summand left symbolic (open continuation).
import FormalRV.Audit.CainXu2026.PhysTCountHeadline
-- The CONSOLIDATED multi-metric resource VECTOR of the SAME exact named physical circuit (+ prep):
-- instantiation-only application of the shared `FormalRV.Resource.comRVec` — `comRVec (…named circuit…)
-- = uRVec (npar_H m) + (∑_{j<m} comRVec (stage j)) + uRVec (QFTinv m)` (named `_reduction`: per-stage
-- summand symbolic), the prep-wrapped variant, and single-metric field projections (e.g. the T-field
-- recovers the standalone comTGateCount headline).  QFT one-qubit/CNOT closed; per-stage integer open.
import FormalRV.Audit.CainXu2026.PhysResourceVectorHeadline
-- CORE-SUBSTITUTED per-field resource equations: the compiled physical Shor circuit's per-field
-- `comRVec` with the CLOSED `mulNLookup` fields + the `mulNAdder`→core decomposition substituted
-- into the gadget-level sums and the window/stage sums collapsed, so every field reduces to
-- `<closed poly in m,numWin,w,n> [+ honest exact leaf/table-bit terms] + 4·m·numWin·(comRVec
-- (gidneyAdderMeasuredPhys …)).F`.  t/h/s/meas fully closed; x closed + honest countX(marshal);
-- cnot/gates/oneQ retain the EXACT table-dependent lookup sum + honest N-dependent adder leaves.
import FormalRV.Audit.CainXu2026.PhysCoreFieldLedger
-- REVIEWER'S FIX 8: the ONE combined statement pairing (A) the SEMANTIC correctness of the EXACT
-- prepared physical Shor circuit run from the ALL-ZERO input |0…0⟩ (prep = Clifford init-to-|1⟩,
-- 0 T / 1 X, so success density equals that from `Shor_initial_state`) with (B) its resource-vector
-- reduction (prep + H-prefix + ∑ stages + QFTinv) — on the SAME named object, under EXACTLY the
-- semantic capstone's genuine Shor preconditions (no h_stage/h_output/h_support).
import FormalRV.Audit.CainXu2026.PhysPreparedCapstone
import FormalRV.Audit.CainXu2026.ResourceCheck
-- COMPREHENSIVE resource-equation audit: ONE classified, non-vacuous computed-vs-reported theorem per
-- above-PPM equation (E3–E13, code rates/params, qubit zones+totals, splits) + a CONSOLIDATED verdict.
-- Fills the two previously-uncovered rows: the E7/E9 lookup-split SELF-CONTRADICTION (⌈33/7⌉=5 vs
-- ⌈33/9⌉=4, machine-checked 5≠4) and the lp_20 code-rate REFUTATION vs the reported 0.29 (2813≠2900,
-- while lp_24's same ≈0.28 IS reported 0.28). All rows `decide` (axiom-clean, #verify_clean-gated);
-- gadget rows ride the verified measured-Gidney/Babbush Toffoli counters.
import FormalRV.Audit.CainXu2026.ResourceAuditComplete
-- DEEP STRUCTURAL resource-equation audit ON TOP of ResourceAuditComplete: for each resource EQUATION a
-- theorem stating whether the paper's equation equals what the FORMALLY-VERIFIED circuit produces —
-- CROSS-CHECKED across BOTH the logical `EGate.toffoli` counter AND the round-9/10 PHYSICAL native
-- `comRVec` T-field of the SAME measured gadget. §1 two-counter cross-check (adder PAPER−2, lookup
-- PAPER+1, phys = 7·logical); §2 per-window 2-lookup structure (forward + Bennett uncompute read);
-- §3 whole-circuit verified total-T re-exposed from `cainxu_compiled_unconditional_ledger` (E-T) +
-- assembled ladder Toffoli (NO-PAPER-FORMULA); §4 ≈50/50 split SUPPORTED by the COMPLETE eight-row
-- Gidney schedule (`cainxu_50_50_supported_by_full_schedule`, rides `Gidney2025.ToffoliReproduction`;
-- per-prime normalized 13138 vs 13140 = 50.0038%, AND full-schedule 50.0043% at BOTH |P|=20806 and the
-- actual |P|=21640) — the single-window 65/35 is a scoped surrogate artifact, NOT the paper's split.
-- Parametric rows RIDE the verified counters by name; concrete rows `decide`; #verify_clean-gated.
import FormalRV.Audit.CainXu2026.ResourceStructuralAudit
-- COVERAGE MAP: closes the STILL-UNCOVERED same-sentence resource claims on TOP of the
-- adder/lookup/ctl-adder Toffoli audit — the "… mid-circuit measurements" halves grounded on
-- the round-9/10 verified `.meas` counters (adder n+2 = paper q_A OURS+2; lookup 2^w−1 = paper
-- 2^{q_a} CONSERVATIVE +1 root), the qubit-width halves (adder 3n+8 grounded on adder_n_qubits;
-- lookup 2q_a+q_w footprint decomposition, exact layout = declared gap), and the balanced/ECC
-- lookup formula→number checks (13, 7, 11, and the loose 550). Plus a consolidated coverage-map
-- theorem + DECLARED-GAPS record (time-efficient/parallel arch, magic distillation, QEC, decoder).
import FormalRV.Audit.CainXu2026.ResourceCoverageMap
import FormalRV.Audit.CainXu2026.PPMEndToEnd
-- ★★★ THE TIME-EFFICIENT ARCHITECTURE (App. F) — previously a DECLARED GAP in
-- `ResourceCoverageMap`, now measured.  `Shor/Program/GE2021QCLA` performs App. F's
-- ripple→carry-lookahead substitution on the frozen GE2021 program (same `Circ` term, one
-- shadowed `GadgetDef`); this module evaluates it at RSA-2048 and measures the LAYER WIDTHS the
-- whole time argument rests on.  Headline: the adder's `4 log n` depth claim is CONFIRMED, but
-- the lookup it sits next to has maximum layer width **1**, capping the kernel speedup at 3.07×
-- against a proxy of ~427×, while the Toffoli count rises 4.17× and the ancilla budget 2.09×.
import FormalRV.Audit.CainXu2026.QCLARecompilation
-- The SAME gap, with every referee objection GRANTED simultaneously: out-of-place adder, one-hot
-- tree lookup, no runways, and windows re-optimised over (g_exp,g_mul). Still 1.64x the claimed
-- runtime and 1.84x the inherited Toffoli count, so the gap is not an artefact of our choices.
import FormalRV.Audit.CainXu2026.QCLACharitableBound
-- CAIN-XU PARALLEL-PPM PROTOCOL, built as App. F specifies it (main.tex:762): one Toffoli layer of
-- width k -> exactly three PPM layers of width 3k (teleport ZZ, then two CZ fix-up layers) with 3k
-- fix-up ancillas. Every emitted layer is checked pairwise site-disjoint. Plus the capacity-P
-- batcher the repo lacked (greedyLayers is width-2), and the CEILING: on vanilla Shor the busiest
-- logical qubit carries 1464 of 4998 statements, so ANY site-disjoint schedule needs >=1464 layers
-- -- average width <= 3.41 against P = 1160.
import FormalRV.Audit.CainXu2026.CainXuPPMProtocol
-- THE PLUG: every statement of that PPM program, mapped through a wire map, discharges the LP
-- surgery obligation at n = 1122 via LPProcAddressable.lpproc_address_list_stepOK. Free (the
-- connector is forall-address-list). Plus the vacuity trap named: out-of-range addresses read
-- zeroRing, so a careless wire map makes StepOK true for measuring NOTHING.
import FormalRV.Audit.CainXu2026.CainXuLPLowering
-- THE SYSTEM LAYER: the same PPM program scheduled into surgery layers (layeringOK discharged as a
-- PROOF FIELD, not a guard) and emitted as an FTQ-VM SysProg with one decode_syndrome per merge and
-- a layer period of 2*tau. Measures what the width-2 restriction costs: 212 layers vs 94.
import FormalRV.Audit.CainXu2026.CainXuSystemLowering
-- PARAMETRIC layered PPM: `LSym` adds the constructor the concrete IR could not express -- a
-- Toffoli LAYER whose WIDTH is a parameter (a loop over a symbolic range, GExpr positions). One
-- symbolic object elaborates at any n, and agrees statement-for-statement with the ground route.
import FormalRV.Audit.CainXu2026.CainXuPPMSym
-- THE ALL-LAYER GAP LEDGER: one row per layer, each measured on a built object, including the two
-- rows that are CORRECTIONS against our own earlier claims (the fix-up deferral rule, and the
-- ancilla framing). G-SYS-D is the gap only the System layer can see.
import FormalRV.Audit.CainXu2026.CainXuAllLayerGaps
import FormalRV.Audit.CainXu2026.Verifier
import FormalRV.Audit.CainXu2026.Codegen
