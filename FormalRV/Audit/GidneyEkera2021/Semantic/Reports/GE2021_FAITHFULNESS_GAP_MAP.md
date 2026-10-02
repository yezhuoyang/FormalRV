# GE2021 Faithfulness Gap Map + Cleanup Plan (2026-07-22)

**Policy supersession, 2026-09-19:** explicit caller use of every callee assertion
is no longer required. Any gap below based solely on that requirement is retired.
Existing sound proofs from actual lowered bodies are accepted and must be reused.
Source binding, complete input scope, logical postconditions, outcome bounds and
unproved semantic assumptions remain correctness requirements. See the
[current status](../../../Semantic/Reports/CHAIN_STATUS_PAPERS.md); dated older entries retain historical evidence.

**Additional arithmetic review, 2026-09-19:** existing proofs of `cuccaroMAJ`,
`cuccaroUMA`, `ctrlAddConst` and `addConstInto` cover their complete authored
coherent assertions and actual parsed calls. Their universal Hoare proofs and
source guards were reviewed; no arithmetic was reproved. These four reviews
passed aggregate and fresh census validation on 2026-09-20.

The removal build, fresh census and source rehash passed; this cleanup adds no
new mathematical proof. See the current status for validation evidence.

**Current logical proof scope, 2026-09-20:** all 36 authored GE2021 specs have
recognized row-conclusion theorems in the frozen checked census; this includes
conditional and prepared judgments and is not a complete-proof count. Ten
assertions have completed individual review, including the four arithmetic rows
above, `gExpAllMeasure`, and the final `ge2021Ideal` assertion. The final parsed semantic
endpoint remains proved. The measurement-address coverage repair generalizes
its existing proof in place; full aggregate compatibility passed. No source guard,
circuit or success bound changed. See the [current paper status](../../../Semantic/Reports/CHAIN_STATUS_PAPERS.md)
and [specification review](../../../DesignReview_2026_09_04/StrictHoareClosureAudit_2026_09_18.md).
The resource-faithfulness audit below has its separate historical scope.

**Readout scope review, 2026-09-19:** the parser's physical record arguments explain
the existing zero-origin local readout theorem. `HoareReadoutAdmission` already
constructs that context for the proved whole program. The local theorem must be
reused. Its correspondence with the generic declaration-based standalone assertion
context is not supplied merely by the theorem name; this review adds no closed-row
count and does not identify an invalid local proof. See the specification review.

Adversarial per-layer audit of the GE2021 Lean pipeline vs the AUTHORITATIVE Python cost model
`Library/1905.09749/source/anc/estimate_costs.py` (NOT the paper tables). 14-agent read-only workflow.
Verdicts: PROVEN-UNCONDITIONAL / RESTS-ON-NAMED-ASSUMPTION / OPEN / NOT-FAITHFUL.

I have all the layer audits and file categorizations. This is a synthesis task — no code changes, analysis only. Producing the two markdown sections.

## PART A — GAP MAP (per pipeline layer vs `estimate_costs.py`)

| Layer | What the Python computes | Our Lean object(s) | Value-faithful? | Schedule-faithful? | Resource-faithful? | Verdict |
|---|---|---|---|---|---|---|
| **L1 — Adder** | `adder_depth = piece_len·2−1`; per-loop Toffoli `= adder_depth·piece_count` (parallel runway pieces) | (A) runway `runwayAddK` + `toffoli_runwayAddK=2k(gSep+1)` (standalone); (B) audited oracle uses full-width serial `cuccaroAdder.circuit bits` (`14·bits` T) | YES (both: `sumCorrect` mod 2^n; `runwayAddK_exact`) | Runway PROVEN parallel (`parallelDepth_runwayAddK_eq`); but audited oracle is SERIAL full-width | Runway gate exact `2·pc·pl` (off by `+pc` vs Python's `−1`); audited oracle NOT runway | **NOT-FAITHFUL** — the parallel-runway object (A) is proven but feeds only the deviation count; the object that actually factors (B) uses full-width serial Cuccaro. `piece_count`/`piece_len` structure never wired into the T-count capstone |
| **L2 — QROM lookup (read)** | `lookup_depth = 2^(exp_window+mul_window)−1` (one Babbush read) | `babbushQROMRead`; `babbushQROMRead_toffoliCount = 2^nAddr−1`; `_word_action` value | YES (`babbushQROMRead_word_action`, kernel-clean) | YES (unary-iteration tree, per-window) | EXACT match `2^(wE+wM)−1` at `nAddr=wEmax+wMmax` (PROVEN, exact not ≤) | **PROVEN-UNCONDITIONAL** for the read primitive in isolation. BUT the Babbush read is NOT welded into the RSA-correctness oracle (that rides `4w·2^w` unary lookup) — see L4 |
| **L3 — Unlookup (√-uncompute)** | `unlookup_depth = 2·√(lookup_depth) ≈ 2·2^{g/2}`, additive, once/inner-loop | `sharedWordRelease` measurement-tree; `toffoli_phaseup` folded into `perLookup` | YES (`sharedWordRelease_perfect`, density, full-coherence, kernel-clean; `SharedReleasePerfectClear` DISCHARGED) | YES (measure-all-then-single-shared-phaseup = Berry App. C) | `6·(2^{g/2}−1)` ≈ **2.91×** Python's `2·√(2^g)` (order Θ(√2^g) correct, constant wrong); pinned at fixed g=10 not optimizer-selected | **NOT-FAITHFUL (resource constant)** — value + schedule PROVEN-UNCONDITIONAL; Toffoli constant ~2.9× high and window not optimized |
| **L4 — Windowed modmult (inner loop body)** | per-window: copy-window, `lookup_depth`, `unlookup_depth`; `inner_loop_count = ceil(n_e·2·mul_in_bits/(exp·mul))` | `ehWindowInPlaceReducedAtMul` → `ehTwoBaseWindowedInPlaceReducedFoldAtMul` | YES (`..._per_term_residues`: result ≡ `(g_k^digit·y)%N`, swap cleared) | YES, genuinely PER-WINDOW at both levels (no per-bit object exists); iteration-count↔`inner_loop_count` only a DOCSTRING claim, no theorem | Lean lookup `4·(wE+wM)·2^(wE+wM)`, `≥` Babbush by `4w`; NO √-unlookup; deliberately conservative | **NOT-FAITHFUL (resource, conservative-by-design)** + iteration-count↔Python **RESTS-ON-NAMED-ASSUMPTION** (docstring `nY+nX = ℓ_exp/wEmax`, no weld theorem) |
| **L5 — ModExp fold + total Toffoli** | `tof_count = (adder_depth·piece_count + lookup_depth + unlookup_depth)·inner_loop_count` = 2.692e9 | `ehTwoBase…FoldAtMul` (success) / `…MeasuredUnarySkeleton` (count); `EHMeasuredUnaryCount` = 2.640e9 | YES modulo EHNoWrap (separate success thread) | PARTIAL — windowed/2-pass measured real; but no `piece_count`/`runway_sep`; count witness instantiates `bits:=2048` UNPADDED while success object pads `cm+rest` | window-count 497,740 ≠ Python 505,480 (~1.5%); Lean MULTIPLICATIVE inline-adder over unpadded n vs Python ADDITIVE adder over padded reg; Lean 2.640e9 UNDERcounts 1.9%; NO weld theorem | **NOT-FAITHFUL** to Python `tof_count` (different structure + ~2% numeric gap = coincidental cancellation, not proof); matches paper PROSE leading-term only |
| **L6 — Deviation / coset+runway** | `classical_dev = inner_loop·piece_count/2^deviation_padding`; `quantum_dev = 4·√(classical_dev)` (all multiplicity inside single √) | `ehTwoBase…_pmDist_le`; `cosetBandStateTwoAtMul_jointWrapBad2_mass_le ≤ 2·mulNumWin/2^cm` | Coset wrap-bad mass PROVEN-UNCONDITIONAL on real coset state | Shape: `(nY+nX)` OUTSIDE √ vs Python all-INSIDE ⇒ `√(nY+nX)≈45×` looser; `mulNumWin≠piece_count` (↔inner_loop); NO piece_count factor; runway mechanism ABSENT (exact adder) | `cm↔deviation_padding` structural but repo uses `cm≈43.6` ≠ Python `≈34–39`; runway deviation modeled CLASSICALLY only (ℚ ratio), never as quantum Born bound | **coset half PROVEN-UNCONDITIONAL** (quantum-faithful `2·mulNumWin/2^cm`); Python-shape tightness **OPEN** (`FoldTightAgreeOff`); runway/piece_count **OPEN** (absent by construction). Honestly self-labeled "MODELING DIFFERENCE" |
| **L7 — QFT + qubit count** | QFT = 0 Toffoli (excluded from `tof_count`); `logical_qubits = piece_width·piece_height·piece_count ≈ 3n` | `scTwoRegIQFT` (QFT); `interleavedPerWindowRecycledFF` (~3n); fused `measuredUnaryPipelineSplitPCSC` (~4n) | QFT: N/A. ~3n recycled object: **INC-3 stage-2b+Tier-3 PROVEN** (`interleavedFF_eq_coh_fromZero`, kernel-clean, from \|0…0⟩); Tier-4 success `≥1/8−ε` PROVEN **modulo ONE named identity** (`RecycledEHInterleavedTier4`) | QFT semiclassical measure-feed-forward = faithful; ~3n object: cross-window-FF coherentization proven EXACT from \|0…0⟩; read-coherentization+fused-bridge = the one named identity | QFT = 0 Toffoli PROVEN (`.t−ladderT=0`, kernel-clean; caveat: RVec-t axis not direct Toffoli-counter; QFT total T≠0 = rotation synth, correctly excluded); ~3n width is `rfl` layout identity, NOT matched to Python `logical_qubits` formula | QFT-0-Toffoli **PROVEN-UNCONDITIONAL**. ~3n recycled circuit ≡ coherent twin from \|0…0⟩ **PROVEN kernel-clean** (`interleavedFF_eq_coh_fromZero`); success `≥1/8−ε` from \|0…0⟩ **RESTS-ON-ONE-NAMED-IDENTITY** (`RecycledPhiTwinMarginal` = recycled-twin good marginal = `phiTwin` good marginal; the ~3n↔~4n phase-transfer, step-8; numerically validated δ≈9e-16, formally open, structurally analogous to proven prototype `recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`) + `EHNoWrap`. Bridge REDUCED from fully-open to one honest assumption (`interleavedRecycled_success_fromZero_of_marginal`) |
| **L8 — Params, recovery, success, shots** | `eh_rsa`: `delta=20, m=ceil(n/2)−1, ℓ=m−20, n_e=m+2ℓ` (=3029); `E(shots)=(s+1)/(1−p_dev)/0.99` | `GE2021Params`; `ehMultiRecover`; `eh_multiSeparating_success_ge`; `expectedShots_law` | Params EXACT (`ge2021_rsa2048`, rfl, n_e=3029); recovery UNIQUENESS proven (`ehMultiRecover_eq_d`) | Success analyzed on IDEAL/coherent QFT = paper-faithful (main.tex:533); multi-run `s` = paper's own good-pair aggregation (not a departure) | `expectedShots_law` VALUE-faithful to formula; `P_deviant` abstract, coupling to `quantum_deviation_error` DEFERRED (M3) | Params **PROVEN-UNCONDITIONAL**; recovery-uniqueness **PROVEN-UNCONDITIONAL**; separating-fraction **RESTS-ON-NAMED-ASSUMPTION** (`EHMultiSeparatingFractionBound`=Ekerå Lemma 2, reportedly discharged for regime `m+2s+2≤sℓ`); success **RESTS-ON-NAMED-ASSUMPTION(EHNoWrap + ideal-QFT)** |

### Named assumptions the WHOLE pipeline rests on

1. **EHNoWrap** (`2^(ℓ+m)+2^ℓ·d ≤ r`) — the paper's OWN `delta=20` order-size / Assumption 1. Carried honestly as a hypothesis throughout every from-zero success capstone, never discharged at RSA scale. Reduces to one irreducible WHP condition: `gcd(p−1,q−1) ≤ 2^c` (density beyond Mathlib; the paper also assumes it).
2. **Ideal-QFT success analysis** (main.tex:533) — success is proven on the coherent/ideal QFT; the paper itself analyzes success on the ideal QFT, so this is paper-faithful. Semiclassical≡ideal Born-marginal equivalence is separately PROVEN (`SemiClassicalTwoRegIQFT`) and welds the resource-faithful semiclassical QFT to the coherent correctness proxy.
3. **Ekerå Lemma 2 separating fraction** (`EHMultiSeparatingFractionBound`) — the multi-run good-pair density; reportedly discharged unconditionally for the regime `m+2s+2 ≤ sℓ` (GE2021: 1030≤2008), else a named obligation.
4. **≥99% classical post-processing + P_deviant / Assumption 2 (masked period)** — enters as the `0.99` factor and the abstract `P_deviant` in `expectedShots_law`; coupling of `P_deviant` to the circuit's `quantum_deviation_error` is the deferred **M3** wiring.
5. **Coset deviation padding `cm`** — the success/separating-mass arithmetic uses `cm≈43.6`, NOT the Python-computed `deviation_padding≈34–39`; honest finding: the minimal ≥1/16 pad FAILS the separating-mass budget, needs +~8 cm bits at s=2.

### Concrete OPEN items (proven ≠ assumed, brutal separation)

- **The T-count capstone is not the Python `tof_count`.** No Lean theorem equates `(nY+nX)·2·mulNumWin·perLookup` (Lean, multiplicative, unpadded) with `(adder_depth·piece_count + lookup + unlookup)·inner_loop_count` (Python, additive, padded). The ~2% numeric near-agreement is coincidental cancellation. (L5)
- **The correct+counted Babbush read is not welded into the RSA-correctness oracle.** The factoring capstone rides a `≥4w×` costlier unary lookup; the Babbush-lookup replacement oracle (`ehTwoBase…Babbush`) is correctness-gated on unproven `BabbushOracleAncillaWeld`/`hweld` and has NO proven Toffoli count. (L2/L4)
- **√-unlookup optimization absent from the oracle.** Repo double-charges a full reverse read; the sqrt-cheap term is only realized in the standalone measured `perLookup`, at a ~2.9× constant. (L3)
- **Python-shape (single-√) deviation tightness — `FoldTightAgreeOff`** is a NAMED, unbuilt obligation; our ε is `√(nY+nX)≈45×` looser. (L6)
- **Runway/`piece_count` deviation has no quantum Born bound** — modeled only as a classical ℚ ratio; the audited oracle uses an exact adder, so the mechanism is absent by construction. (L6)
- **~3n recycled object marginal-correctness — INC-3** (`RecycledEHInterleavedDeferral`, `hReadTail`/`hcarry` stubbed). The ~3n width is a `rfl` skeleton; it has NO value/success/factoring theorem. The object that factors is ~4n. (L7)
- **Iteration-count = `inner_loop_count`** is a docstring claim, no Lean theorem; `bits:=2048` unpadded in the count witness vs `mul_in_bits=2086` padded in Python. (L4/L5)

---

## PART B — FILE CLEANUP PLAN (per-file)

### The "two different objects" duplicate pairs (which member dies)

| Pair | FAITHFUL member (KEEP) | NON-FAITHFUL member (DIES) | Distinguishing axis |
|---|---|---|---|
| **#1 Deviation per-window vs per-bit** | `EHMeasuredUnaryPCSCFused.ge2021_measuredUnaryPCSC_fused_factors_at_paper_count` — dev = `(nX+nY)=numWindows` (÷wEmax, matches `estimate_costs.py:171`) | **`RecycledEHPerKickTelescope`** — dev = `A+B = n_e` BITS (over-counts by ≈exp_window; violates the `/exp_window` divisor) + rests on unproven `hAgg` + **0 importers** | exponent-axis deviation multiplier: windows vs bits |
| **#2 ~3n literal recycling (WIP twin)** | fused object achieves 1/8−ε via algebraically-equal `scTwoRegIQFT` | `RecycledEHInterleavedDeferral` INC-3 — stubbed `hcarry→hcarry`, T2 deferred, **0 importers** (OPEN, not competing-proven) | literal wire-recycling vs marginal-equal proxy |

### DELETE — legacy (broken / dead / superseded)

| File | Reason | Importers |
|---|---|---|
| `ScratchBanded.lean` | BROKEN — imports deleted `EHQFTAQFTTCount`, cannot compile | none |
| `RecycledEHPerKickTelescope.lean` | NOT-FAITHFUL (per-bit dev) + rests on `hAgg`; dead leaf | none |
| `RecycledEHIdealGapCapstone.lean` | exclusive support of telescope only | telescope only |
| `RecycledEHUnitKick.lean` | exclusive support of telescope only | telescope only |
| `RecycledEHIdealSigmaBound.lean` | exclusive support of telescope only | telescope only |
| `EHWindowStepMeasured.lean` | DEAD — dirty non-foldable shared-tree read, self-declared superseded by `EHWindowStepMeasuredUnary` | none |

### MOVE → `FormalRV/QFT/` (paper-agnostic semiclassical/recycled QFT library)

| File | Reason (general?) | Importers to rewrite |
|---|---|---|
| `SemiClassicalQFT.lean` | generic measure-feed-forward IQFT, 0 real EH refs | Recycled* cluster, SemanticLedger |
| `SemiClassicalQFTMarginal.lean` | general | same |
| `SemiClassicalQFTBornCapstone.lean` | general | same |
| `SemiClassicalQFTMultiControl.lean` | general | `RecMarginalScratch`, SemanticLedger |
| `SemiClassicalQFTIQFTIdentify.lean` | general | same |
| `SemiClassicalTwoRegIQFT.lean` | general (1 comment-only EH ref); already cross-imported by `Gidney2025/MeasuredDensityWeld` | `Gidney2025/MeasuredDensityWeld.lean`, EH measured chain |
| `DenIIIBornBridge.lean` | Born-marginal↔density bridge, 0 EH refs, cross-imported by Gidney2025 | `Gidney2025/MeasuredDensityWeld.lean:99` + intra-dir |
| **Category (c) Recycled QFT crux** (`RecycledOutcomeRecord`, `RecycledLadderCapstone`, `RecycledTwoRegCapstone`, `RecycledFaithfulQFT`, `RecycledFaithfulCrux`, `RecycledFaithfulBased`, `RecycledFaithfulIQFTBridge`, `RecycledTwoRegFaithful`, `RecycledFaithfulPaperOrder`, `RecycledTargetMarginal`) | paper-independent semiclassical≡coherent QFT crux (abstract kicks, no EH arith) | intra-cluster + `RecMarginalScratch`, SemanticLedger |

### MOVE → `FormalRV/Shor/EkeraHastad/` (general EH lattice post-processing, shared by GE2021 + Gidney2025; currently physically in `Audit/Gidney2025/`)

| File | Reason | Importers to rewrite |
|---|---|---|
| `EkeraHastad.lean` (Gidney2025 copy) | general classical reduction; **dedup vs GE2021 copy required** | GE2021 dir + Gidney2025 dir |
| `EkeraCombinatorics.lean` | pure `Int.bmod` combinatorics; **fix stale `Shor.CFS` header** | Gidney2025 aggregate |
| `EkeraEndToEnd.lean` | general | intra + `EHTwoBaseFoldSuccess` |
| `EHRecovery.lean` | general (self-flagged vacuous at s=1) | multi-run chain, `EHWeldedPerOutcomeA2` |
| `EHRecoveryComputable.lean` | general witnesses | `CFS/EHWeldedPerOutcomeA2` |
| `EHMultiRunSeparating.lean` | general s-run recovery | GE2021 importers + Gidney2025 |
| `EHSeparatingFraction.lean` | general bridge (or retire — s=1 vacuous) | Gidney2025 |
| `EHExpectedShots.lean` | general negative-binomial shots law | `GE2021FromZeroEndToEnd`, `EHMeasuredUnary*`, `EHWeldedExpectedShotsEndToEnd` |

### KEEP → Audit (paper-specific; DEFAULT for all EH/coset/runway/resource content)

All `EHMul*`, `EHWindow*`, `EHGray*` (coset+runway+two-base fold, incl. reversible-twin/coherent-QFT proxies which are legitimately value/marginal-welded — do NOT delete); all `EHResource*`, `EHFoldTight*`, `EHTwoBaseFold*`, `Coset*`, `Runway*`, `ModExpAt*`, `ShorComposed*`; `GE2021Params`, `GE2021FromZeroEndToEnd`, `EkeraHastad*` (GE2021 wiring copies), `EndToEnd`, `SemanticLedger`, `EHMeasuredUnary*` chain, `EHSemiClassicalQFTToffoli`, `EHMeasuredUnaryPCSCFused`; audit-infra (`Hardware`, `L1_Algorithm`, `L2_Arithmetic`, `L3_PPM`, `L4_Code`, etc.); `RecycledEH*` per-bit weld cluster (category b — the ONLY files with a proven ≥1/8 recycled-EH bound, non-faithful per-bit but current dependency substrate); `RecycledEHInterleaved*` (category d — live ~3n effort).

### FLAGGED — categorizers DISAGREED / UNSURE (human/build check BEFORE acting)

| File | Flag | Why |
|---|---|---|
| `EHSemiClassicalQFTToffoli.lean` + `EHMeasuredUnaryPCSCFused.lean` | **DETACHED ROOT PAIR (F1)** | The headline fused capstone is imported ONLY by `EHSemiClassicalQFTToffoli`, which NOTHING imports. It silently drops out of `lake build FormalRV.Audit.GidneyEkera2021`. Any plan MUST re-attach `EHSemiClassicalQFTToffoli` to the aggregator, else the from-zero fused subtree vanishes. |
| `RecMarginalScratch.lean` | **OPEN(orphan)** | 4135-line "Scratch", ROOT (0 importers), imports Recycled+SemiClassical. No sorry. Confirm no unique load-bearing lemma before delete. |
| `RecycledEHInterleavedDeferral.lean` + whole `Recycled*` cluster (~26 files) | **OPEN(WIP)** | INC-3 stubbed; 0 importers; orphaned from every factoring capstone. Keep/relocate to `Recycled/` sub-dir IF ~3n effort stays live; else deletable — needs a human decision on whether ~3n is a live goal. |
| Category (b) per-bit `RecycledEH*` welds (`RecycledEHWeld`, `RecycledEHKickForm`, `RecycledEHM5Kick`, `RecycledEHPhysFoundation`, `RecycledEHWindowed*`, etc.) | **KEEP-but-FLAG** | files-Recycled says KEEP (only proven ≥1/8 recycled-EH bound); files-duplicates implies the whole Recycled cluster is orphaned/relocatable. DISAGREEMENT on whether these are load-bearing — build-check before any move. |
| `EHWindowInPlaceFold.lean`, `EHWindowInPlaceTwoCoset.lean`, `EHWindowInPlaceTwoCosetPostQFT.lean` | **KEEP-FOR-NOW** | old non-`-At` footprint, superseded by `-At` family but STILL consumed by `EHTwoBaseFold*`/`EHFoldComposition`. Not dead today; deprecate only after consumers migrate. |
| `EndToEnd.lean`, and ROOT leaves (`EHMeasuredUnaryCount`, `EHFullFootprintOracle`, `EHOracleBabbush`, `GE2021ResourceAudit`, `EHStreamInstantiabilityGuard`, `ExpWindowModNRound`, `ModExpAtStreamReduction`, `EHAsymSelectedCosetStatePrep`, `EHSelectedCosetStatePrep`) | **KEEP→Audit, orphaned** | ROOTs imported by nothing but clean, legitimate leaf audit theorems / capstone bundles. Not stale; do not delete. |
| Two `EkeraHastad.lean` files + stale `Shor.CFS.EkeraCombinatorics` header | **DEDUP REQUIRED** | move must dedup/rename before path-rewrite. |

### SAFE EXECUTION ORDER

1. **Pre-flight build baseline** — `lake build FormalRV.Audit.GidneyEkera2021` green; RE-ATTACH `EHSemiClassicalQFTToffoli` to the aggregator FIRST (F1) so the fused subtree is actually in the build before any edits.
2. **Delete leaves (no importers) — safest, do first:** `ScratchBanded` → then the telescope chain bottom-up: `RecycledEHPerKickTelescope`, then `RecycledEHIdealGapCapstone`, `RecycledEHUnitKick`, `RecycledEHIdealSigmaBound` (each verified 0 external importers) → then `EHWindowStepMeasured`. **Rebuild checkpoint** after this block.
3. **Orphan confirmations (build-gated, do NOT delete blindly):** `RecMarginalScratch`, `RecycledEHInterleavedDeferral` + Recycled cluster — only after a human confirms ~3n is not a live goal and a build check shows no unique lemma is referenced.
4. **Move QFT library → `FormalRV/QFT/`:** move the 7 `SemiClassicalQFT*`/`DenIIIBornBridge` files FIRST (leaf-most in the QFT DAG), rewrite imports + namespaces, rebuild; THEN the category-(c) Recycled QFT crux cluster rooted at `RecycledOutcomeRecord`. Rewrite the ~15 import lines in `RecMarginalScratch`, `SemanticLedger`, `Gidney2025/MeasuredDensityWeld`. **Rebuild checkpoint** (both `Audit.GidneyEkera2021` and `Audit.Gidney2025` trees).
5. **Move EH lattice library → `FormalRV/Shor/EkeraHastad/`:** dedup the two `EkeraHastad.lean` first, fix the stale `EkeraCombinatorics` header, then move the 8 files (they pull `Shor.OrderFinding.EncodingAgnostic`, `Shor.CFS.EkeraLemma7/EkeraSuccess`, `Shor.WindowedTimeCost` — carry those deps). Rewrite import paths in ALL importers: GE2021 dir (`EHFlatLadderEndToEnd`, `EHMeasuredUnaryEndToEnd`, `EHResourceCircuitMultiRunEndToEnd`, `EHTwoBaseFoldSuccess`, `GE2021FromZeroEndToEnd`, `EkeraHastad`), Gidney2025 dir (aggregate + 9 files), and `CFS/EHWeldedPerOutcomeA2`. **Full-tree rebuild checkpoint** (this move touches two audits + CFS).
6. **Final:** `lake build` the whole repo; confirm both `Audit.GidneyEkera2021` and `Audit.Gidney2025` aggregates green and that the re-attached fused capstone still builds.

Conservative default applied throughout: where categorizers disagreed or a file was a clean orphan, marked **KEEP + FLAG** rather than DELETE. Only 6 files are unambiguous deletes (all 0-importer or broken); everything else is move-with-import-rewrite or keep.

---

# PART C — FILE CLEANUP EXECUTION PLAN (<=10 files/folder)
Total 187 files in Audit/GidneyEkera2021/. Target: every folder <=10; Audit = paper-specific only.
STATUS: PLAN READY, EXECUTION HELD until the parallel Gidney2025 refactor finishes (shared QFT/, Shor/EkeraHastad/).

## F1 — CRITICAL PRE-FIX (do FIRST): re-attach `EHSemiClassicalQFTToffoli` to the aggregator `Audit/GidneyEkera2021.lean` so the headline fused capstone (`EHMeasuredUnaryPCSCFused`) is actually in the build; today it silently drops out.

## Folder sizes (all KEEP <=10? NO: ['KEEP Modexp/Coset', 'KEEP Oracle/Babbush'])

### DELETE  (6)
  - EHWindowStepMeasured.lean
  - RecycledEHIdealGapCapstone.lean
  - RecycledEHIdealSigmaBound.lean
  - RecycledEHPerKickTelescope.lean
  - RecycledEHUnitKick.lean
  - ScratchBanded.lean
### DELETE (per-bit non-faithful cluster)  (8)
  - RecycledEHKickForm.lean
  - RecycledEHM5Kick.lean
  - RecycledEHPhysFoundation.lean
  - RecycledEHWeld.lean
  - RecycledEHWindowedInc1.lean
  - RecycledEHWindowedKickInterface.lean
  - RecycledEHWindowedMarginal.lean
  - RecycledEHWindowedPhysical.lean
### DELETE? (orphan; build-check first)  (1)
  - RecMarginalScratch.lean
### KEEP Capstone  (6)
  - EHFlatLadderEndToEnd.lean
  - EndToEnd.lean
  - GE2021FromZeroEndToEnd.lean
  - SemanticLedger.lean
  - ShorComposed.lean
  - ShorComposedFinal.lean
### KEEP Deviation/Fold  (3)
  - EHFoldComposition.lean
  - EHFoldHybridAgreeOff.lean
  - EHFoldIdealComposedWeld.lean
### KEEP Deviation/FoldTight  (6)
  - EHFoldTightConcrete.lean
  - EHFoldTightConcreteCapstone.lean
  - EHFoldTightConcreteHdev.lean
  - EHFoldTightConcreteHpp.lean
  - EHFoldTightConcreteHstep.lean
  - EHFoldTightPmDist.lean
### KEEP Deviation/Resource  (8)
  - EHResourceCircuitMultiRunEndToEnd.lean
  - EHResourcePhysNonvacuous.lean
  - EHResourceRealCircuitCapstone.lean
  - EHResourceRealCircuitPhys.lean
  - EHResourceRealCircuitUncond.lean
  - EHResourceRealMarginal.lean
  - EHResourceReindex.lean
  - EHResourceSeparatingMass.lean
### KEEP Deviation/ResourceLedger  (3)
  - GE2021ResourceAudit.lean
  - GE2021ResourceLedger.lean
  - Gidney2019QuantumDeviation.lean
### KEEP Infra  (10)
  - Codegen.lean
  - Hardware.lean
  - L1_Algorithm.lean
  - L2_Arithmetic.lean
  - L3_PPM.lean
  - L4_Code.lean
  - PhysicalSyndrome.lean
  - SystemZones.lean
  - Verifier.lean
  - WorkloadAssembly.lean
### KEEP Modexp/AtMul  (10)
  - ModExpAtFullOutput.lean
  - ModExpAtLayoutAdapterInstance.lean
  - ModExpAtReductionBound.lean
  - ModExpAtReductionDirect.lean
  - ModExpAtReductionWeld.lean
  - ModExpAtResidueInstance.lean
  - ModExpAtSameObjectWeld.lean
  - ModExpAtStreamReduction.lean
  - ModExpAtUnmul.lean
  - ShorModExpAt.lean
### KEEP Modexp/Coset  (13)
  - CosetDeviationCircuitTied.lean
  - CosetDeviationVsPaper.lean
  - CosetFactoringCircuitPrepared.lean
  - CosetFactoringSucceeds.lean
  - EHAsymSelectedCosetStatePrep.lean
  - EHCosetBandSwapWireBridge.lean
  - EHCosetEncodedMarginal.lean
  - EHGroupFibreResidue.lean
  - EHLookupAddCosetBridge.lean
  - EHSelectedCosetOffBad.lean
  - EHSelectedCosetStatePrep.lean
  - EHSelectedRepOffBad.lean
  - TranscodeBand.lean
### KEEP Modexp/MulCoset  (7)
  - EHMulConcreteCapstone.lean
  - EHMulFromZeroCapstone.lean
  - EHMulFromZeroInit.lean
  - EHMulInitPrep.lean
  - EHMulTwoCoset.lean
  - EHMulTwoCosetPlacement.lean
  - EHMulTwoCosetPrep.lean
### KEEP Modexp/MulFold  (3)
  - EHMulFoldTwoBase.lean
  - EHMulPartialWindow.lean
  - EHMulSuccess.lean
### KEEP Modexp/MulPass  (5)
  - EHMulFootprint.lean
  - EHMulInPlace.lean
  - EHMulPass.lean
  - EHMulScratchPrep.lean
  - EHMulStep.lean
### KEEP Modexp/Runway  (10)
  - DivModNAt.lean
  - EHControlQFTPhaseLocal.lean
  - EHStreamInstantiabilityGuard.lean
  - PaddedRevFamily.lean
  - RunwayBornWeight.lean
  - RunwayDeviationGapMap.lean
  - RunwayOffsetMarginal.lean
  - RunwayOffsetPreserved.lean
  - RunwayStateLift.lean
  - RunwayWrapCoupling.lean
### KEEP Modexp/TwoBaseFold  (5)
  - EHTwoBaseFold.lean
  - EHTwoBaseFoldEnc.lean
  - EHTwoBaseFoldEncAt.lean
  - EHTwoBaseFoldNorm.lean
  - EHTwoBaseFoldNormAt.lean
### KEEP Modexp/TwoBaseFoldSuccess  (6)
  - EHTwoBaseFoldAdapter.lean
  - EHTwoBaseFoldAdapterAt.lean
  - EHTwoBaseFoldAdapterWeldAt.lean
  - EHTwoBaseFoldPmDist.lean
  - EHTwoBaseFoldSuccess.lean
  - EHTwoBaseFoldSuccessAt.lean
### KEEP Modexp/WindowInPlace  (7)
  - EHWindowInPlaceFold.lean
  - EHWindowInPlaceFoldAt.lean
  - EHWindowInPlaceReduced.lean
  - EHWindowInPlaceReducedAt.lean
  - EHWindowInPlaceTwoCoset.lean
  - EHWindowInPlaceTwoCosetAt.lean
  - EHWindowInPlaceTwoCosetPostQFT.lean
### KEEP Modexp/WindowPass  (10)
  - EHPartialWindow.lean
  - EHWindowPassBabbush.lean
  - EHWindowStepBabbush.lean
  - EHWindowStepMeasuredUnary.lean
  - EHWindowStepMeasuredUnaryTwinConj.lean
  - ExpWindowModNRound.lean
  - ExpWindowPassModN.lean
  - ExpWindowPassReduced.lean
  - InPlaceMulData.lean
  - InPlaceMulDataAt.lean
### KEEP Oracle/Babbush  (11)
  - EHBennettOracleWeld.lean
  - EHComposedCircuitWeld.lean
  - EHFullFootprintMarginal.lean
  - EHFullFootprintOracle.lean
  - EHOracleBabbush.lean
  - EHOracleBornWeld.lean
  - EHOracleResourceVectorAudit.lean
  - EHOracleTCount.lean
  - EHOracleTCountPaperWeld.lean
  - EHPackagedCapstone.lean
  - EHSemiClassicalQFTToffoli.lean
### KEEP Oracle/GrayBennett  (5)
  - EHGrayBennettDensityPipeline.lean
  - EHGrayBennettMeasuredDensity.lean
  - EHGrayBennettOracleChannel.lean
  - EHGrayBennettPipelineWeld.lean
  - EHGrayBennettValueWeld.lean
### KEEP Oracle/GrayOracle  (4)
  - EHGrayCapstone.lean
  - EHGrayMeasOracle.lean
  - EHGrayOracle.lean
  - EHGrayOraclePaperWeld.lean
### KEEP Oracle/Measured  (8)
  - EHMeasuredUnaryCount.lean
  - EHMeasuredUnaryEndToEnd.lean
  - EHMeasuredUnaryMultiRun.lean
  - EHMeasuredUnaryOracleChannel.lean
  - EHMeasuredUnaryPipeline.lean
  - EHMeasuredUnaryResourceVector.lean
  - EHMeasuredUnarySemiClassical.lean
  - EHMeasuredUnarySuccess.lean
### KEEP Oracle/MeasuredPC  (3)
  - EHMeasuredUnaryPC.lean
  - EHMeasuredUnaryPCSCFused.lean
  - EHMeasuredUnaryPCSemiClassical.lean
### KEEP Recycled/Interleaved  (2)
  - RecycledEHInterleaved.lean
  - RecycledEHInterleavedDeferral.lean
### KEEP Setting  (5)
  - EHNoWrapDischarge.lean
  - EHNoWrapRSASetup.lean
  - EHNoWrapReindex.lean
  - EHNoWrapStructural.lean
  - GE2021Params.lean
### MOVE -> FormalRV/QFT/RecycledCrux  (12)
  - RecycledFaithfulBased.lean
  - RecycledFaithfulCrux.lean
  - RecycledFaithfulIQFTBridge.lean
  - RecycledFaithfulPaperOrder.lean
  - RecycledFaithfulQFT.lean
  - RecycledLadderCapstone.lean
  - RecycledOutcomeRecord.lean
  - RecycledTargetMarginal.lean
  - RecycledTwoRegCapstone.lean
  - RecycledTwoRegFaithful.lean
  - SwapRelocation.lean
  - WirePermSwapNetwork.lean
### MOVE -> FormalRV/QFT/SemiClassical  (7)
  - DenIIIBornBridge.lean
  - SemiClassicalQFT.lean
  - SemiClassicalQFTBornCapstone.lean
  - SemiClassicalQFTIQFTIdentify.lean
  - SemiClassicalQFTMarginal.lean
  - SemiClassicalQFTMultiControl.lean
  - SemiClassicalTwoRegIQFT.lean
### MOVE -> FormalRV/Shor/EkeraHastad  (3)
  - EkeraHastad.lean
  - EkeraHastadEndToEnd.lean
  - EkeraHastadFaithfulOracleWeld.lean

## SAFE EXECUTION ORDER (build-verified batches, after the other agent finishes)
1. Build baseline green + F1 re-attach `EHSemiClassicalQFTToffoli`. Rebuild.
2. DELETE the per-bit non-faithful cluster + dead leaves (0 external importers) bottom-up: RecycledEHPerKickTelescope, RecycledEHIdealGapCapstone, RecycledEHUnitKick, RecycledEHIdealSigmaBound, RecycledEHWindowed*, RecycledEHKickForm, RecycledEHM5Kick, RecycledEHPhysFoundation, RecycledEHWeld, ScratchBanded, EHWindowStepMeasured. Rebuild.
3. Build-check RecMarginalScratch (4135-line orphan): delete only if no unique lemma is referenced.
4. MOVE general -> FormalRV/QFT/ (SemiClassical* + Recycled crux) with namespace/import rewrites; coordinate namespace with the Gidney2025 agent (it already cross-imports SemiClassicalTwoRegIQFT + DenIIIBornBridge). Rebuild both Audit trees.
5. MOVE general -> FormalRV/Shor/EkeraHastad/ (Ekera* + EH recovery) — DEDUP the two EkeraHastad.lean copies with the Gidney2025 agent first. Rebuild both trees.
6. REORG the remaining paper-specific files into the Audit subfolders above; keep the ~3n object in Recycled/Interleaved (user: KEEP). Rebuild after each subfolder batch.
## Two folders to split at execution (currently 11-12):
- `Modexp/Coset` (11) -> `Modexp/Coset` + `Modexp/CosetEncoded` (EHCosetEncoded*, EHGroupFibre*, EHSelectedRep*)
- `Oracle/Babbush` (12) -> `Oracle/Babbush` + `Oracle/OracleWeld` (EHBennett*, EHComposed*, EHPackaged*)
All other folders <=10.


---

## ✅ EXECUTED & VERIFIED GREEN (2026-07-22)

The cleanup+reorg was applied and both audit aggregates build clean: `lake build FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.Gidney2025` -> **Build completed successfully (9288 jobs), 0 errors** (up from baseline 9066: the F1 fix re-attached the previously-detached fused capstone subtree).

- 15 non-faithful/dead files DELETED (per-bit recycled cluster + ScratchBanded/EHWindowStepMeasured/RecMarginalScratch). 0 survive.
- 19 general QFT-crux files MOVED to `FormalRV/QFT/{SemiClassical, RecycledQFT/Crux, RecycledQFT/Support}`.
- 153 paper-specific files REORGANIZED into 25 Audit subfolders; **every folder <=10, 0 files flat at the GE2021 top level**.
- ~3n object KEPT at `Audit/GidneyEkera2021/Recycled/Interleaved/` (per user decision).
- Straggler fix: 6 aggregator imports had trailing comments (skipped by the first regex pass); rewritten + 543 stale old-path build artifacts cleaned.


## GE2021 Hadamard leaf semantic preflight, 2026-09-18

The candidate `HoareHadamardsSemantic` proves the complete source-owned quantum,
classical and outcome columns, including physical validity, by consuming the existing
coherent `hadamards_block` under every amplitude binder and the row's own guard.
Its parsed-call theorem binds that result to the actual lowered Hadamard gadget;
`parsed_body_call_free` checks that the source body has no nested gadget calls.
The read-only check passed three clean, one dependency and one contract-use gate.

Evidence: `tmp/ge-hadamards-semantic-preflight-checked/validation.json`. No source,
circuit, bound or precondition changed. This is a semantic wrapper and audit improvement,
not a newly discovered paper or transcription bug. It is not yet installed or in the
validated aggregate. Normal module validation, a fresh census and strict closure review
remain pending; no exact closed-row count or completed-paper claim is made.


**Additional leaf semantic candidates, 2026-09-18:** GE2021 `cPrepConst` and
CainXu2026 `hadamards` now have checked wrappers for their complete logical columns,
consuming their existing universal Hoare rows and bound to their own parsed bodies.
Both bodies are call-free. The read-only preflight is recorded in
`tmp/additional-leaf-semantics-checked/validation.json`; normal aggregate validation,
fresh census, installation and strict closure review remain pending. Source clauses,
circuits, success bounds and all closed-row counts are unchanged.


## Correction to census scope, 2026-09-18

The maintained parsers find 152 authored spec rows across the three audited sources,
including their `use` dependencies. The earlier 134-row census was restricted to
the designated programs' call graphs. Its implementation and consumption counts must
not be described as covering every authored spec. No row is removed from the goal.

The strict audit now lists all 152 rows. The 18 additional declarations
have unknown implementation/closure status pending the full census; this is not a claim
that their existing proofs are absent or false. This is an audit-scope correction, not
a paper defect, source transcription change or new proof milestone. Exact closure
counts remain uncertified, and no complete paper proof is closed.

Additional rows:

- GE2021: `mulInPlaceConst`, `holdCtrl`.

- CainXu2026: `qclaSumOut`, `qclaCompute`, `qclaOutOfPlace`, `qclaFanout`, `qclaFanoutInv`, `qclaMask`, `qclaCtrlInPlace`, `qclaInPlaceStd`, `qclaOutOfPlaceStd`, `qclaCtrlInPlaceStd`, `qclaPieceAdd`, `qclaRunwayAdd`, `mulInPlaceConst`.

- Gidney2025: `gidneyMeasReverse`, `gidneyMeasLastRev`, `gidneyModAddBack`.

Evidence: `tmp/all-authored-specs-20260918.json`; strict audit JSON and Markdown.


## Two further GE2021 logical leaf candidates, 2026-09-18

New wrappers supply full SourceSemanticAt from the universal authored Hoare Blocks
for cxCascade and cPrepMasked. Both explicitly discharge physical validity, quantum
and classical assertions, and outcomes none. Actual parsed bodies are checked
call-free. The cascade binding covers arbitrary admitted strides, extending the
previous unit-stride binding. Every physical bound and separation comes from the
row's own requires; the wrappers take no external implementation hypothesis.

The read-only Lean checks pass nine clean, two dependency and two contract-use gates.
Evidence: `tmp/ge-additional-leaf-semantics-checked/validation.json`. All 1510 active
aggregate inputs rehashed unchanged. Normal module checks, installation and the fresh
implementation census are pending, so neither row is newly certified in the strict
audit yet. No source claim or success bound changed, and no paper bug is asserted.


## Hadamard semantic wrapper installed and aggregate-checked, 2026-09-18

The complete logical source columns and parsed call binding are installed and included in the
source-aware aggregate and fresh census. The proof consumes the existing coherent Hoare row;
the parsed body is checked to have no nested gadget calls. Strict closure review and the
paper-level caller chains remain separate obligations. No complete-paper count increases.
Evidence: `tmp/readout-canonical-migration/canonical-installation/validation.json`.


## Additional leaf wrappers installed and validated, 2026-09-18

The complete logical wrappers for GE2021 `cPrepConst` and CainXu2026 `hadamards`
are installed. Their normal modules, full frozen aggregate, fresh implementation
census and post-install source refresh pass every required gate. Each parsed-body
binding and Hoare-row consumption gate is included in the installed closure.
Source clauses, circuit bodies and success bounds are unchanged. The strict closure
audit remains separate; no exact totally-closed-row count or complete-paper claim
is inferred from this validation. Evidence:
`tmp/readout-canonical-migration/canonical-installation/validation.json`.


## Three logical leaf rows individually certified, 2026-09-18

Following the successful frozen aggregate, fresh full-source implementation census,
installation and source refresh, strict review certifies GE2021 `hadamards` and
`cPrepConst`, and CainXu2026 `hadamards`. Each proof consumes the complete universal
Hoare Block, binds its actual parsed body, proves validity from its own requires,
and discharges quantum, classical and outcome columns. Each body is checked call-free.

At least three of the 152 authored rows are now individually certified. The exact
total remains uncertified while other rows await review or proof; no complete paper
proof is closed. The fresh census includes the 18 formerly unlisted declarations.
Evidence: `tmp/three-leaf-strict-reviews-20260918/validation.json` and the strict audit.


## Checked coherent-consumer package installed, 2026-09-18

The mapped-band language extension, record selection/composition helpers and
third-loop coherent step-call consumers passed the frozen normal aggregate and
a fresh census of all 152 authored specs, and are now installed. The grammar
documentation was updated. No .prog or .qppm source changed in this package.

Strict review now individually certifies at least five logical leaf rows:
GE2021 hadamards, cPrepConst, cxCascade and cPrepMasked; CainXu2026 hadamards.
Each has its full logical claim, actual parsed binding and physical validity
proved from its own requires through its universal Hoare row and call-free body.
The exact total remains uncertified; no paper proof is complete. The new coherent
third-loop adapters are integrated support, not a closed coherent parent invariant
or reverse cancellation proof. The parent must still author its phase and origin guard.

Evidence: `tmp/loop3-coherent-consumers-normal-package-retry2/canonical-installation/validation.json`,
`tmp/loop3-consumer-final-retry2-validation.json`, and
`tmp/five-leaf-strict-reviews-20260918/validation.json`.


## Measured-row scope review and repairs, 2026-09-19

The old GE exponent-measurement proof ties cb to measurementBase(v), the parent's
ctrl+1+measLaChain address. CainXu's transport inherits that restriction. The actual
authored gadget guards permit other disjoint addresses, including zero. Passing
the old SemanticAt theorem therefore does not certify every authored instance.
This is a proof-coverage omission, not a paper bug or a circuit/spec transcription bug.

Two new modules prove the universal Hoare support, full semantic outcome and actual
literal-call lowering for both source gadgets with cb as a free physical argument.
They use the maintained emLower/emCellCom semantics and emLoop_word_contract, decode
every geometric condition from the existing source guard, and construct record origin
zero in the literal-call context. Both probability-one bounds are unchanged.
No source premise, .prog, .qppm, circuit body or success bound was changed.

The review also checks the current complete GE readout and Gidney gQftStage claims,
with explicit absolute-context wrappers and call-free parsed bodies. These two
existing implementations do not carry the parent-specific cb restriction.

The combined four-module check passes 32 clean and nine dependency gates. All 1034
copied import artifacts, the archived 1540-source aggregate and three metadata files
were rehashed. Normal-module integration, fresh bindings/census and strict recording
are pending. The certified minimum remains eight; these four are closure candidates,
not four new certifications yet. No whole-paper proof is complete.

Evidence: `tmp/measurement-closure-checked/validation.json`.
