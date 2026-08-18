/-
================================================================================
  AUDIT — gidney-ekera-2021, 20M qubits / ~8 h (arXiv:1905.09749)
================================================================================
  Per-paper audit folder, uniform structure (Hardware · SystemZones · L1_Algorithm ·
  L2_Arithmetic · L3_PPM · L4_Code · Verifier · WorkloadAssembly · Codegen).  Every
  file lives in ONE flat namespace `FormalRV.Audit.GidneyEkera2021`.  See
  `GidneyEkera2021/README.md` for claim, settings, approach, and the per-layer
  ledger + GAP.

  Verify:  `lake build FormalRV.Audit.GidneyEkera2021`
-/
-- ★★★★★★ WHAT GE2021 ASSUMES RATHER THAN PROVES, named so it can be USED and FLAGGED.
-- main.tex:533 — "when we analyze the success probabilities … we assume the use of an ideal QFT
-- even though the implemented QFT is technically an approximation" — and main.tex:1088-1092
-- enumerates the retry-risk budget as FOUR sources (topological, approximation from runways+coset
-- ONLY, distillation, classical post-processing).  The QFT synthesis error is NOT among them, so the
-- headline 31% at n=2048 excludes it by construction.  §3 additionally PROVES that main.tex:1093's
-- "assuming independence" combination never exceeds the union bound — i.e. it is the OPTIMISTIC side.
-- ⚠ Discharges nothing; see GE2021_IDEAL_QFT_GAP_AND_PLAN.md.
import FormalRV.Audit.GidneyEkera2021.PaperAssumptions
import FormalRV.Audit.GidneyEkera2021.Infra.Hardware
-- The coset/runway machine FACTORS (concrete oracle, one composed circuit) — kernel-clean.
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.CosetFactoringSucceeds
-- …and on a genuinely CIRCUIT-PREPARED input |0…0⟩ (one prep+QPE circuit) — closes audit seam G1, kernel-clean.
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.CosetFactoringCircuitPrepared
-- Measured-weld (gap 4): the Shor bound AND the measured Toffoli count on ONE genuinely-measured count-bearing gate
-- (measWindowedModNEncodeGate, egate_matches_rev PROVEN via measurement-uncompute) — kernel-clean.
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtResidueInstance
-- Reduction weld (gap 4, ride the LITERAL multiplyAddAt): the Shor bound AND the HONEST count decomposition
-- tcount = multiplyAddAt + adaptOutReduce, on a block containing multiplyAddAt literally — CONDITIONAL on a now-SATISFIABLE
-- (non-T-free) ModExpAtReductionAdapter (the T-free version is provably unsatisfiable). Kernel-clean.
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtReductionWeld
-- Toward the UNCONDITIONAL literal-multiplyAddAt reduction read-out (direct-eg route): foundational, kernel-clean infrastructure.
-- The whole weld reduces to ONE remaining gate (R2: a windowed inverse-mod-mul with quotient-uncompute in the stacked layout).
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtFullOutput   -- S1: multiplyAddAt full-output (M1/M2/M3) + decodeReg↔cuccaro bridge
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.DivModNAt            -- S3: q_start-shifted divModN reduction at the accumulator band
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.TranscodeBand        -- S4: T-free interleaved→big-endian band mover
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.PaddedRevFamily      -- S7a: padded rev family + anc-generic egate_matches_rev (native anc)
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.InPlaceMulData       -- reusable in-place mod-mul on the data band (transcode bridge, numWin≤2)
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.InPlaceMulDataAt     -- reusable in-place mod-mul on the data band (relabel route, ANY numWin)
-- HONEST STATUS of the literal-STACKED-multiplyAddAt weld (ModExpAtReductionDirect): NOT cleanly achievable. multiplyAddAt is a
-- MEASURED EGate (babbushLookupAddAt/EGate.mz, irreversible) that produces only the UN-reduced forward product; the bridge-reuse
-- in-place gate therefore (a) is CONDITIONAL on the named measurement-uncompute obligation `UnmulSpecRfree`, and (b) renders the
-- literal multiplyAddAt FUNCTIONALLY DECORATIVE (the reused reversible windowedModNMulInPlace does the real in-place work). The
-- UNCONDITIONAL gap-4 answer is the MEASURED-gate weld (ModExpAtResidueInstance.ge2021_measEncode_shor_AND_count).
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtReductionDirect
-- Discharge of the UnmulSpecRfree obligation: a concrete reversible `unmulConcrete` (= reverse of a Bennett-reversible mirror of
-- the measured count gate, proven to agree with multiplyAddAt on clean inputs) makes egRfree's residue UNCONDITIONAL
-- (egRfree_matchesResidue_unconditional : a real ModExpAtEncodedMatchesResidue instance). Caveat persists: multiplyAddAt stays
-- FUNCTIONALLY DECORATIVE in egRfree (the in-place multiply is the reused windowedModNMulInPlace via inPlaceMulDataAt).
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtUnmul
-- ★ FULL END-TO-END BOUND on the literal-multiplyAddAt-containing reversible gate: egRfree_shor_AND_count gives the Shor success
-- bound ≥ κ/(log₂N)⁴ AND the honest count decomposition (multiplyAddAt + reversible reconstruction + 2·divModNAt + in-place
-- finisher) on egRfree — UNCONDITIONAL (only standard sizing + ShorSetting), kernel-clean. Caveat: multiplyAddAt is functionally
-- decorative (in-place work = reused windowedModNMulInPlace); the bound rides the padded reversible family egRfree provably matches.
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtReductionBound
-- ★ THE SAME-OBJECT WELD (no cheating): ge2021_oracle_correct_AND_counted_AND_bound states ORACLE CORRECTNESS + TOFFOLI COUNT +
-- the SHOR BOUND all about the IDENTICAL gate measWindowedModNEncodeGate. The count is THAT gate's honest count, NOT multiplyAddAt's
-- forward-only 2.58e9 (which is NOT the oracle and is NOT presented as a resource result). Resource is attached only to a
-- gate whose semantics are proven.
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtSameObjectWeld
-- ★ THE EKERÅ–HÅSTAD (EH) SHORT-DLP HEADLINE — the EH content GE2021 actually runs (n_e ≈ 1.5n exponent qubits),
-- in place of the standard single-register order-finding alias. Wires the PROVEN EH stack into this audit by REUSE:
--   • ge2021_ekera_hastad_per_run  — UNCONDITIONAL (kernel-clean): per-run success ≥ 1/8 on the paper's EH measurement
--     formula ehProb, AND deterministic RSA factor recovery (2a+1, 2b+1) from the short DL d = a+b of N = (2a+1)(2b+1).
--   • ge2021_ekera_hastad_amplified — CONDITIONAL on an EkeraDLPSuccess witness (carries Lemma 1/Lemma 2): push-to-1 bound.
-- Honest carried obligations are documented in the file header (oracle-Born weld; Lemma 1/2 lattice distribution; n_e=1.5n sizing).
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastad
import FormalRV.Audit.GidneyEkera2021.Infra.L1_Algorithm
import FormalRV.Audit.GidneyEkera2021.Infra.L2_Arithmetic
import FormalRV.Audit.GidneyEkera2021.Infra.L3_PPM
import FormalRV.Audit.GidneyEkera2021.Infra.L4_Code
import FormalRV.Audit.GidneyEkera2021.Infra.PhysicalSyndrome
import FormalRV.Audit.GidneyEkera2021.Infra.SystemZones
import FormalRV.Audit.GidneyEkera2021.Infra.Verifier
import FormalRV.Audit.GidneyEkera2021.Infra.WorkloadAssembly
import FormalRV.Audit.GidneyEkera2021.Infra.Codegen
import FormalRV.Audit.GidneyEkera2021.Capstone.ShorComposed
import FormalRV.Audit.GidneyEkera2021.Capstone.ShorComposedFinal
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ShorModExpAt
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ModExpAtLayoutAdapterInstance
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.CosetDeviationCircuitTied
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapReindex
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHCosetEncodedMarginal
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.EHControlQFTPhaseLocal
import FormalRV.Shor.SelectedCosetFootprintSuperposition
-- Accumulator-level coset off-bad bridge: POSITIVE engine for the lookup-add (window-shift) map
-- (accMapState_shift_offBad_cosetState) + the separated-dilation GUARDRAIL for the plain exact/no-wrap
-- gate (dilated_sameIdeal_forces_full_badMass: branches with SEPARATED dilation constants admit no
-- common-ideal σ/badY with mass < 1; no concrete same-target EH branch pair exhibited yet).
import FormalRV.Shor.SelectedCosetAccumulatorBridge
-- ★ EH branch on the ACTUAL paper-faithful lookup-add/coset SYNTACTIC circuit (uc_eval of
-- cosetModMulCircuitOf at a := ehModexpGroupTarget, y := 1): accumulator branch off-bad =
-- cosetState(target), mass ≤ numWin/2^cm both sides. Per-branch; the controlled (exponent-addressed)
-- lookup-add oracle is the precise remaining gap toward the two-register lift.
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.EHLookupAddCosetBridge
-- ★ The exponent-ADDRESSED (controlled) lookup pass: exponent windows read from the REGISTER as quantum
-- address bits; ONE pass + verified divider = EXACT %N branch target, with the FULL basis-branch
-- Gate.applyNat characterization (registers preserved, working scratch clean, quotient = honest garbage).
-- ⚠ Exact-%N SANITY layer (quotient garbage blocks the coherent lift) — NOT the coset/runway path.
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassModN
-- ★ The paper-faithful REDUCED table layer: ehWindowPassReduced = the same combined-address pass with
-- mod-N-canonicalized tables (offsets < N, l.667-670) and NO divider; row/branch-sum equivalence to the
-- fixed-branch reduced lookup circuit (runningSum ∘ cosetWindowConst) + branch residue. Remaining
-- gate-level step: the Tfam-generic band-value fold (expStepInv is expTable-hardwired).
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassReduced
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.EHSelectedCosetOffBad
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHSelectedRepOffBad
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldComposition
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulStep
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceReduced
-- ★ Round 29: the genuinely TWO-COSET (both registers coset-represented, main.tex l.1007) uc_eval STATE
-- action of the actual in-place gate `ehWindowInPlaceReduced_on_cosetBandStateTwo` + the injective paired
-- embedding `bandEmbed2`. The joint off-bad Born-mass engine is the documented remaining seam.
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCoset
-- ★ Round 38: the POST-QFT wrapper for the Round-37 two-coset one-pass pre-QFT summed transfer. Feeds the
-- generic `control_qft_summed_good_transfer` on the SAME physical/ideal states via the register-order
-- (`add_comm`) dimension cast (`expTopIdx = eBaseDefault + numExpWin*wE` data-first ↔ `(a+b)+dimT`
-- control-first).  No new circuit; the actual reduced in-place gate survives under `uc_eval (liftedTwoRegQFT …)`.
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCosetPostQFT
-- ★ Round 39: the REAL multi-window MULTIPLICATIVE fold.  A literal `List.foldl` of `ehWindowInPlaceReduced`
-- across windows carrying the multiplicative residue `mulResidue` (NOT the additive `foldedExpPass`), with a
-- one-pass `normSqDist` distance (≤ (∑‖c e‖²)·4·numWin/2^cm), an ideal residue trajectory, a `t`-pass
-- deviation bound (≤ t·that), and the single-base `g^e % N` specialization at `t = numExpWin`.
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFold
-- ★ Round 40: toward the paper-faithful TWO-BASE EH oracle + a MEASURED good-outcome bound.  The mixed
-- two-base schedule realises `(g^x·y_inv^y) % N`; the two-base folded gate carries a t-pass deviation bound;
-- and a generic `normSqDist → summed good-outcome` transfer upgrades the fold to a measured bound (PRE-QFT).
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFold
-- ★ Round 42: the UNITARY-SAFE `pmDist` deviation chain (the QFT-compatible route the review asked for).
-- One-pass + telescoped t-pass `pmDist` bounds on the literal two-base folded gate (≤ (nE1+nE2)·sqrt(4·…)),
-- via `pmDist_matrix_unitary_invariant` (gate isometry) — replacing the permutation-only `normSqDist`.
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldPmDist
-- ★ Round 44: the NORMALIZED post-QFT measured bound (the two `pmNorm ≤ 1` side conditions discharged into
-- `∑ₓ∑ᵧ‖c x y‖² ≤ 1` via the exp-superposition normalization `pmNorm (cosetBandStateTwoExpSuperR)² = ∑ₑ‖c e‖²`);
-- and the DATA-band encoding `enc` orthonormal over `Fin N` (Deliverable B) + the ideal-target data-side kron.
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNorm
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldEnc
-- ★ Round 45: the REAL control-front bit-reversal adapter closes the ideal marginal → group-fibre weld.
-- Physical good prob of (folded oracle + bit-reversal adapter + coherent QFT) ≥ EH group-fibre good prob − error.
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapter
-- ★ Round 46: EH-side ≥ 1/8 ingredients — the uniform-input L² normalization, the group-fibre ≥ 1/8 (no-wrap),
-- and the exact-width `groupFibre_width_bridge` toward a physical `≥ 1/8 − error` capstone (assembly unblocked).
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccess
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHPartialWindow
-- ★ Round 63: the ACTUAL variable-width IN-PLACE reduced multiply gate `ehWindowInPlaceReducedAt`
-- (`forward reduced pass ; accYSwap ; inverse reduced pass`) on the partial-window footprint — the per-term
-- `Gate.applyNat` action + residues (result `(g_k^(windowV w e k)·y) % N`, cleared `0 mod N`), lifting the
-- Round-62 forward pass into the in-place multiply object the fixed-width success machinery understands.
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceReducedAt
-- ★ Round 64: the ONE-PASS variable-width TWO-COSET STATE layer — the genuine
-- `uc_eval (Gate.toUCom … (ehWindowInPlaceReducedAt …))` action on `cosetBandStateTwoAt` + the off-bad
-- AGREEMENT `ehWindowInPlaceReducedAt_onePass_twoCoset_offBad_univ` + both bad-masses, the variable-width
-- analogue of `EHWindowInPlaceTwoCoset`.
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCosetAt
-- ★ Round 67: the variable-width multiplicative FOLD of `ehWindowInPlaceReducedAt` across exponent windows +
-- its t-pass pmDist telescope `ehWindowInPlaceReducedFoldAt_pmDist_le` on the literal folded gate — the
-- partial-window analogue of `EHWindowInPlaceFold` + the pmDist part of `EHTwoBaseFoldPmDist`.
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFoldAt
-- Round 69: the variable-width adapter/post-QFT pmDist TRANSPORT — the Round-68 two-base bound survives
-- `permState (cosetBandSwapV)` + `colReindex (adapterDim_eqV)` + `flatControlBitReverse` + `liftedTwoRegQFT`
-- (`adapter_post_qft_pmDist_leAt`), still on the literal folded gate.
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapterAt
-- Round 70: the variable-width ideal encoded weld + coherent-QFT group-fibre marginal + physical good-outcome
-- transfer, and the PARTIAL-WINDOW ≥1/8−error success capstone (no window-divisibility, via `widthsOf`).
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldEncAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNormAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapterWeldAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccessAt
-- Round 71: attack the multiplication-window exactness blocker (numWin*wM=bits) — dependency audit + the
-- multiplication partial-window arithmetic / syntactic address crossing / reduced table (EHMulPartialWindow).
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulPartialWindow
-- Round 72: build the circuit object removing numWin*wM=bits at its root — the bits-wide variable-mul footprint
-- + the swap leg (no hbits) + the variable-mul step skeleton (EHMulFootprint).
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulFootprint
-- Round 75: the hbits-free variable-mul reduced-pass + in-place-multiply oracle path (EHMulPass, EHMulInPlace)
-- — the drop-in replacement for ehWindowInPlaceReducedAt without numWin*wM=bits.
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulPass
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulInPlace
-- Round 76: the one-pass two-coset STATE / off-bad / pmDist stack ported onto the hbits-free gate
-- ehWindowInPlaceReducedAtMul (EHMulTwoCoset) — pmDist bound on the new gate with NO numWin*wM=bits.
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCoset
-- Round 77: the hbits-free AtMul fold → two-base → post-QFT transport → group-fibre ≥1/8 SUCCESS capstone
-- (EHMulFoldTwoBase, EHMulSuccess) — the Round-70 coherent-QFT success theorem with numWin*wM=bits FULLY removed.
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulSuccess
-- Round 78: the from-|0…0⟩ initialization weld for the AtMul capstone (EHMulInitPrep) — exponent leg a real
-- npar_H circuit; data-band layout a CONCRETE wireBasisPerm placement (not equivOfCardEq).  Syntactic contig
-- coset prep + wire-perm-as-gate (Deliverable D) remain blocked on permGate ancilla headroom.
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulInitPrep
import FormalRV.Shor.SelectedCosetDataRefute
import FormalRV.Audit.GidneyEkera2021.Capstone.SemanticLedger
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHSemiClassicalQFTToffoli

-- ~3n interleaved recycled circuit (INC-3): stage-2b + Tier-3 (semiclassical ≡ coherent twin from |0…0⟩)
-- + Tier-4 success ≥1/8−ε modulo the ONE named identity RecycledPhiTwinMarginal.  Attached so the main
-- build continuously verifies it (previously detached — which hid the Tier-4 bugs).
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleavedTier4
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.PhiTwinMarginalPort
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDirectSuccess
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibrePhysicsOnly
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledHperReduction
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalFold
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.LadderFibreMarginal
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalFoldInv
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalRefGuard
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFoldEquality
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledRefAdvance
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.SemiClassicalFibreMarginal
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.LadderSemiClassicalFibre
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibreDirect
-- ★ `hper`'s RIGHT-HAND SIDE, closed exactly: the real semiclassical ladder's control marginal IS
-- `fibreControlMass` — the same `def` RouteBCapstone's `hper` names, not a lookalike.  §3 states the
-- residue (one equality of CIRCUITS, recycled vs ladder) as a typed obligation.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.LadderFibreControlMass
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.ApproxPrepTransfer
-- ⚠ The two repairs to `ApproxPrepTransfer`, proved rather than described: its transfer is stated
-- over `Finset.univ`, where the conclusion follows from normalisation alone, and the `Good`-set
-- version it is named for did not exist at the amplitude level.  §3 also REFUTES, as a theorem, the
-- plan of deriving the agreement hypothesis from a `pmDist` bound — an ℓ² bound constrains the size
-- of the discrepancy, never its support, so it forces `B = Finset.univ` at any strength.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.ApproxPrepGoodSet
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.BridgeFreeAudit
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFlatBridge
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledBandDefect
-- ⚠★ THE ERROR TERM, BOUNDED.  Every Route-B headline concludes `1/8 − ehWindowError ≤ mass`, and
-- until now the ONLY theorem mentioning `ehWindowError` bounded it BELOW by 0 — so the floor could be
-- negative and the conclusion free (vacuity shape (e)).  This gives the general sufficient condition
-- `2048·M·W² < 2^cm` and instantiates it at `witnessS`, the one setting where `EHNoWrap` is proved,
-- yielding a STRICTLY POSITIVE floor.  §4 exhibits parameters where the bound fails, so it is real.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowErrorBound
-- ⚠★★★★★ THE BAND DEFECT, NO LONGER CONDITIONAL.  `RecycledBandDefect.read_band_contains_no_record_wire`
-- is guarded by `kctrl ≤ recBaseFF`, which its own docstring discharged in PROSE.  This discharges it
-- by computation at the SAME parameters where `WindowErrorBound` puts `EHNoWrap`, `hbits` and a
-- positive floor: `kctrl witnessS 9 = 12`, `recBaseFF 9 101 40 24 = 423`.  ⇒ `hper`'s LHS is a
-- WORK-register marginal there, 411 wires below the exponent records.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.BandDefectAtWitness
-- ★★ THE BAND REPAIR, HALF DONE.  `OutputDiagonalAgrees` mentions NO index map, so it transfers to
-- the record-band observable verbatim: the repair costs NO new physics premise.  What it does cost is
-- the closed form, because `fibreState` puts its control in the HIGH bits while the record band is the
-- LOW bits — proved, not asserted.  The residue is ONE named obligation, `RecordFibreClosedForm`.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandReduction
-- ★★ THE PREMISE CLASS IS DIMENSIONALLY COHERENT.  `kctrl` does NOT depend on `wEmax`, so the
-- dimension equation `kctrl = (nWin+1)·wEmax` is solvable — refuting "the reduction can never be
-- instantiated".  At `(4, 106, 40, 24, 2)`: `EHNoWrap`, `hbits`, `interleavedDimFF = kctrl + eBase`
-- (426 = 12 + 414) and a positive floor all hold.  ⚠ §3: the band defect survives the match.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.DimensionMatchedWitness
-- ★★★★★ THE BAND REPAIR'S SECOND HALF.  `RecordBandReduction` left `RecordFibreClosedForm` open and
-- proved `fibreState` cannot satisfy it (control in the HIGH bits).  This builds the mirror reference
-- — control in the LOW bits — and proves the closed form, so the obligation is INHABITED.  ⇒ every
-- INDEX fact of the repaired `hper` is discharged; what remains is the physics (diagonal agreement).
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordFibreClosure
-- ⚠★★★★★★ THE TWO BAND OBSERVABLES ARE DIFFERENT FUNCTIONS — and it is proved on the SHIPPED one.
-- `RecycledBandDefect.the_two_indexings_differ` separates the two INDEX MAPS (a `Nat` fact); every
-- "the observables differ" control until now was the content-free `¬ (∀ x y : ℝ, x = y)`.  §2 proves
-- by `rfl` that the generic `partialMeasBandMassOf` IS `recycledControlMass`'s body, and §3 exhibits
-- a density with record-band mass `1` and `partial_meas_index` mass `0` at the same outcome.
-- ⚠ Simulation (`.recycle_design/validate_record_band_marginal.py`, full density matrices, block-0
-- validated): the RECYCLED circuit's record-band marginal reproduces the EH fibre mass to 2.8e-16,
-- while the SHIPPED `partial_meas_index` band is off by 0.25–0.91 — against a 1/8 floor.  Bare reset
-- and scrambled record order also break it, so the probe is not blind.  ⇒ the repair target is right
-- and the shipped reading is not a relabelling.  ⚠ Not a circuit claim: no theorem here evaluates
-- `c_eval` on `interleavedPerWindowRecycledFFCoh`.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandSeparation
-- ⚠★★★★★★ CORRECTION to `RecordFibreClosure`.  Its `recordBandMass_eq_fibreMass_of_diag` demands a
-- POINTWISE diagonal identity — which its own consumer does NOT need (the reference `σ` is a free
-- parameter, so `σ := c_eval C rho` makes `hdiag` literally `rfl`) and which is plausibly FALSE for
-- the recycled circuit (its reused window register is RESET, so the output diagonal vanishes where
-- `recordFibreDensity` does not).  ⇒ the single remaining obligation is BAND-SUMMED, not pointwise.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandObligationCollapse
-- ⚠★★★★★★ TWO ERRATA + THE COHERENT TUPLE.  (1) `DimensionMatchedWitness`'s matched tuple does NOT
-- put the records in the read band: at (4,106,40,24,2) the record band is nWin·wEmax = 8 wires while
-- kctrl = 12, so the top-kctrl band ALSO covers the 4 reused-window wires; `matched_dimension`'s
-- `426 = 12 + 414` is a true equation about `eBase`, not `recBaseFF` (which would need 430).  That
-- tuple is also internally inconsistent — its own `matched_windowError` uses a 4-window schedule
-- while the dimension clause uses nWin = 2 — so `matched_tuple_meets_four_premises` conjoins four
-- TRUE clauses describing no single instance.  (3,107,40,24,4) fixes all of it: eBase = 414 still,
-- record band = 4·3 = 12 = kctrl, D = 429 = 12 + 417, schedule = 4 = nWin, and 3 ∣ 3, 3 ∣ 9.
-- (2) `RecordBandObligationCollapse.repaired_hper_of_band_summed` is the IDENTITY: its antecedent
-- `RecordFibreClosedForm … (c_eval c rho) …` UNFOLDS to its own consequent (proved by `Iff.rfl`).
-- ⇒ it is content-free; the real obligation is still `recordBandMass_eq_fibreMass_of_diag`'s `hdiag`.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecordBandTopBand
-- ⚠★★★★★★ DEFECT REGISTER — ✅ FIXED 2026-08-02.  `recordResetBody = CNOT ctrl rec ; X ctrl` carries
-- an UNCONDITIONAL `X`, and its own docstring says it belongs inside `Com.meas ctrl (…) Com.cskip` —
-- which the prototype `recycledStageRec` does.  `RecycledEHInterleaved.windowRecyclePerBit` used to
-- apply it BARE, negating the reused window wire on the |0⟩ branch instead of resetting it.  It now
-- folds the guarded cell; §2 pins the repaired shape by `rfl`, so a revert breaks the build.
-- ⚠ It also corrects the MOTIVATION in `RecordBandObligationCollapse` §3 (which said the circuit
-- "resets" the window); that module's theorem was correctly scoped, its stated mechanism was not.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowResetDefect
-- ✅★★★★★★ THE REPAIR, APPLIED.  `windowRecyclePerBitGuarded` restores the prototype's
-- `Com.meas ctrl (…) Com.cskip` guard, and §3 proves the SHIPPED recycler IS it, at EVERY `wEmax`.
-- ⚠ Simulation (`.recycle_design/validate_window_reset_defect.py`): the guarded form matches the
-- analytic `sin²(θ/2)` to 3.3e-16 while the bare form is off by 0.375 — the guarded one is RIGHT.
-- The substitution changed `perWindowBodyCoh` → `interleavedPerWindowRecycledFFCoh` →
-- `recycledControlMass`/`recycledRealGoodMass`; the `MeasFixed` transport was RE-PROVED against the
-- guarded cell and `interleavedFF_eq_coh_fromZero` still holds.  Nothing was grandfathered.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowResetRepair
-- ★★★★★★ THE RE-INSTANTIATION TARGET.  `SeamInstanceImpossibility` forces `S.bits ≥ 9`; the only
-- setting available was `witnessS` at `bits = 414`.  `smallS` is a SECOND `EHWeldSetting` — `N = 11`,
-- `g = 2` (primitive root, `r = 10`), `bits = 63` — meeting ALL FOUR constraints jointly (`EHNoWrap`,
-- `hbits`, dimension, error bound).  ⚠ The binding constraint is `cm ≥ 17` (the coset register), not
-- the `≥ 9` floor: `3·17 = 51` of the 63 bits. 6.6× narrower than `witnessS`.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.SmallMatchedSetting
-- ⚠★★★★★★ CORRECTION + THE REAL TARGET.  `smallS` meets the four AUDIT constraints but FAILS the
-- PROGRAM's window model: the program tiles exponents EXACTLY (`nExp = numMults·wExp`, plus
-- `nA % wExp = 0`), while the Audit side allows a partial last window — so matching forces
-- `wEmax ∣ ℓ` and `wEmax ∣ (ℓ+m)`.  `matchedS` (ℓ=m=2, N=55=5·11, g=2 of order 20, bits=63) satisfies
-- BOTH models, and its exponent structure (nExp=6, numMults=3, wExp=2, nA=4) is the program's
-- SHIPPED values ⇒ only `bits` (6→63) and `N` (15→55) must change.
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.MatchedProgramSetting

-- The BUNDLED restatement of the from-|0…0⟩ end-to-end capstone: its 37 flat hypotheses sorted into
-- ten category-pure, independently-constructible bundles, with the paper's sole analytic gap
-- (`EHNoWrap`, Assumption 1) hoisted to a standalone top-level binder, and the five-way conclusion
-- split so a consumer can require ONE conjunct.  Carries the machine-checked NON-WEAKENING obligation
-- (`nonweakening_signature_identical` : the derived-from-bundles theorem's type is literally the
-- original capstone's Prop) and 20 `#verify_clean` gates — in the default target ON PURPOSE, since a
-- gate that no build root reaches never runs.
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021CapstoneBundles

-- ★★★ THE ANTI-VACUITY CERTIFICATE for the bundles above.  `#verify_clean` certifies HOW a theorem
-- was proved, NEVER that its hypotheses can hold AT ONCE — a sibling paper in this repo shipped a
-- flagship whose hypotheses were jointly contradictory and every gate still passed.  `joint_witness`
-- exhibits ALL TEN bundles AND the standalone analytic gap `EHNoWrap` SIMULTANEOUSLY at ONE concrete
-- non-degenerate configuration (N=3599=59·61 odd, composite, not a power of two; s=8; numWin=2;
-- nX=2 genuine exponent windows), with ZERO hypotheses carried — `EHNoWrap` and the analytic pad
-- threshold `hcm` are both PROVED.  In the default target ON PURPOSE.
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021JointWitness
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021MeasuredWitness
-- ★ THE IDEAL-QFT VERDICT.  GE2021's algorithm with the coherent (ideal) QFT substituted for the
-- semi-classical one -- the paper's OWN analysis device (main.tex analyses the ideal QFT), so it is
-- the single sanctioned divergence.  Carries `GE2021IdealQFTAssumptions` with visible arity, the
-- non-vacuity controls, and an OPEN-ARROW LEDGER naming what is NOT claimed.
-- ⚠ WAS OUTSIDE THE BUILD GRAPH until 2026-08-11, so its 14 `#verify_clean` gated NOTHING.
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021IdealQFTVerdict
-- ★★★★★★ SPEC (4d) — THE STAGE-4 EXPONENT FOOTPRINT — DISCHARGED AT THE **SHIPPED** ENVIRONMENT.
-- `GE2021SpecBackbone` Part E could only close it at `envW 2 1` (a setting where the multiply-add is
-- under-windowed and its arithmetic wrong): after the 2026-08-13 `numWinMul` repair the instantiated
-- stage 4 has a 16800-entry `Circ.wires` list and a single `rfl` over it dies with "(kernel)
-- excessive memory consumption detected".  This module closes it at `numWinMul = 8` itself, via the
-- parametric `Circ.wires`-over-`forRange` union lemma in `Shor.Program.WiresFootprint`, and adds the
-- `eWin := 0` refutation AT THE SAME ENVIRONMENT with witness wire 402.  In the default target ON
-- PURPOSE: a `#verify_clean` gate no build root reaches never runs.
import FormalRV.Audit.GidneyEkera2021.GE2021Stage4Footprint
