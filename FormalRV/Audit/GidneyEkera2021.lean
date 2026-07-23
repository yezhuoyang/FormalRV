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
