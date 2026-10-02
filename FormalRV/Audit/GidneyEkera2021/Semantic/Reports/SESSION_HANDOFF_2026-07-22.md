# GE2021 Audit — Session Handoff (2026-07-22)

Branch `audit/ge2021-eh-oracle-m1`. All files below verified first-hand this session:
`export PATH="/c/Users/yezhu/.elan/bin:$PATH"; lake env lean <file>` → exit 0, every `#verify_clean`
ACCEPTS, axioms ⊆ {propext, Quot.sound, Classical.choice}. No sorry/native_decide/new axiom.

---

## 1. Headline state — the paper-faithful arithmetic object

One kernel-clean literal `BaseCom` circuit,
`EHMeasuredUnaryPCSCFused.measuredUnaryPipelineSplitPCSC`, that factors RSA from |0…0⟩,
carrying **all three paper-faithful pieces on ONE syntactic object**:

- **Paper √-unlookup measured oracle** (select-swap, zero-ancilla, `pipelinePCOracle` = the 2nd stage).
- **Paper semi-classical QFT** `scTwoRegIQFT` (measure-and-feed-forward), NOT the coherent QFT.
- **Canonical third-party Toffoli count** (`comRVecComponentwiseUpper`) on the oracle stage.

Capstone `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count` (EHMeasuredUnaryPCSCFused.lean):
(i) full 5-conjunct from-|0…0⟩ factoring (separating mass ≥(1/2)(1/8)^s−s·dev, positive mass,
E(shots) law, EH lattice recovery = d, RSA factor split) on the fused object's own Born marginal
`P_fused`; (ii) canonical √-Toffoli count on the fused oracle stage. **Rests on EHNoWrap ONLY** (the
paper's own Assumption 1) + mechanical/regime/RSA side-conditions.

## 2. New this session (all kernel-clean)

| File | Delivers |
|---|---|
| `EHMeasuredUnarySemiClassical.lean` | SC-QFT swap on the Gap-A object: `P_meas_SC = P_meas` via the proven `scTwoRegIQFT_partialMeasDensity_eq`; full factoring on the semi-classical object |
| `EHMeasuredUnaryPCSemiClassical.lean` | Same on the Gap-B PC (√-unlookup) object |
| `EHMeasuredUnaryPCSCFused.lean` | **The fused object** — one literal BaseCom (√-oracle + scTwoRegIQFT), unified factoring+count |
| `EHSemiClassicalQFTToffoli.lean` | **Semi-classical QFT = 0 Toffoli** (no CCX; the whole `.t` is the single-qubit Rz ladder). Whole-circuit Toffoli = measured √-oracle count + 0. **Confirmed by the paper source** (`estimate_costs.py` `tof_count` excludes the QFT) |
| `RecycledEHM5Kick.lean` | Reusable control-split D-lemmas (`control0_kron_split_*`, `kick_hA0/hA1_of_body`) |
| `RecycledEHWindowedInc1.lean` | Window-kick def + hA0 + value factoring `g^E=∏_b(g^{2^b})^{testBit b}` |
| `RecycledEHWindowedMarginal.lean` | **Swing crux REUSED**: window-register recycled≡coherent = `RecMarginalIdentityFaithfulCore` verbatim; marginal weld to the fused windowed object (W-A/W-B) |
| `RecycledEHWindowedKickInterface.lean` | Interleaved kick-interface (K1/K2) under the ideal ΦEH interface |
| `RecycledEHWindowedPhysical.lean` | Physical transport P1/P2/P2i (see §4 — PARTIAL) |

Deleted: `EHQFTAQFTTCount.lean` (counted the COHERENT QFT — abandoned per the hard rule that resource
must be counted on the semi-classical object, not the coherent proxy).

## 3. Two facts pinned from the PAPER SOURCE

The GE2021 source **exists in-repo**: `Library/1905.09749/source/anc/estimate_costs.py` (arXiv ancillary;
the "no source" note was wrong). It confirms, authoritatively:
- **Modexp is EXPONENT-WINDOWED** (per-window, `n_e/exp_window` modmults; `tof_count =
  (adder·piece_count + lookup + unlookup)·inner_loop_count` ≈ 2.7e9). NOT per-bit.
- **QFT contributes 0 Toffoli** (not in `tof_count`) — matches `EHSemiClassicalQFTToffoli`.
- **Deviation is per-window**: `quantum_dev = 4·√(inner_loop_count·piece_count/2^deviation_padding)`.

The in-repo **PPM / lattice-surgery / surface-code layer** (`FormalRV/PPM`, `/QEC/Codes/Surface`,
`/System`) is the lowering target: it provides width (`numQubits`) + depth (`seqDepth`) + magic +
measurement resource, and a concrete run-observe descent for the windowed multiplier
(`Shor/WindowedShorPPMFactoryE2E.lean`) → SysCall schedule. "Ready to lower" = a descent bridge for
our measured object (not built).

## 4. The recycled QFT (Fig. 2) — state & the ONE open seam

The recycled QFT (one reused exponent wire → ~3n qubits) was **already built** (prior session):
`recTwoRegFaithful`, `recycledEH_success_ideal` (≥1/8 EH success, EHNoWrap + kick interface), the
recycled≡coherent cross-dim crux `RecMarginalIdentityFaithfulCore_holds` — all kernel-clean.

**Option B (one-object WINDOWED recycled)** — the faithful object matching `estimate_costs.py` on BOTH
axes (~3n qubits AND ~2.7e9 Toffoli). Progress this session:
- **Swing crux: REUSED** (RecycledEHWindowedMarginal.lean). The ~40-round cross-dim identity applies to
  the window register verbatim — the hardest historical risk is gone.
- **Make-or-break: RESOLVED** (numerics `scripts/validation/legacy/validate_windowed_kick_interface.py`): the
  interleaved windowed circuit (`wexp` bits double-duty = modmult address AND QFT-measured) matches the
  fused windowed object for `wexp>1`, non-vacuously (negative control 4/4, avoided the CrossDim
  degeneracy trap). W-A reuses per-bit-within-window.
- **Ideal success: PROVEN** — `recycledEH_windowed_physical_success_exactKick` (P2i): the LITERAL
  concrete windowed recycled circuit achieves ≥1/8 under the exact ΦEH kick interface. Since **the paper
  analyzes success on the ideal oracle/QFT** (main.tex:533), this IS the paper's own success criterion.

**THE ONE OPEN SEAM (physical axis):** the clean physical `1/8 − ε` needs **δ = 0** — a *prep-schedule
reconciliation* between the recycled circuit's `BR-prefix · prepVec0Two(ΦEH)` state and phiTwin's
`flatControlBitReverse · permState(cosetBandSwap) · fold · init` state. **Numerically δ = 0** (recycled-
physical pre-QFT == fused-physical pre-QFT, 0.0), but the Lean identity is a *new large object* (the same
granularity gap Inc 1 found at the operator level, now at the state/pmDist level). `RecycledEHWindowedPhysical`
P1/P2 transport the good-set sum across δ as a **free hypothesis** (honest, not faked); P2 = `1/8 − ε − 2δ`.
Closing = build the recycled≡fused prefix identity, then P2 collapses to `1/8 − ε`, EHNoWrap+params only.

## 5. Named seams (the paper carries these too — not "gaps" to close)

- **EHNoWrap** (Assumption 1, order-size) — named hypothesis throughout.
- **P_deviant** (E(shots) deficit); classical lattice-reduction efficiency (delegated as the paper does).
- **Rotation T-synthesis** of the QFT's Rz's: the AQFT-drop stack (`Core/ApproxQFT`,
  `PPM/Gadgets/QFT/AQFTCliffordTBoundary`) exists and gives an exact Clifford+T count with a derived
  drop error — but per the hard rule this is counted on the SEMI-CLASSICAL object (0 Toffoli; the Rz
  ladder is the subdominant, paper-neglected rotation cost), NOT the coherent QFT.
- **PPM descent** for the measured object (the in-repo PPM layer exists; the bridge is not built).
- **δ = 0 prefix reconciliation** (§4) — the sole open piece for the physical windowed recycled `1/8 − ε`.

## 6. Numerics ledger (`.recycle_design/`)

`validate_fused_pc_sc.py`, `validate_m5_kick.py`, `validate_windowed_register_recycled.py`,
`validate_windowed_kick_interface.py` — all model the PHYSICAL gadget (wrap-bad set), all checked
against `estimate_costs.py`. Lesson recorded: the M5 numerics first mis-modeled with an idealized
permutation; the windowed-kick numerics fixed the negative control to avoid a self-confirming test.

---

## 7. ★★★ CORRECTION (2026-07-22, later session) — THE δ = 0 CLAIM OF §4/§5 IS FALSE

**FINDING (numerics-first, `scripts/validation/legacy/validate_prep_reconciliation.py`, exact mirror of the
LEAN closed-form gadget action `SfwdAtMul/VoutAtMul/SinvAtMul/CoutAtMul` EHMulTwoCoset.lean:207-227):**

- **δ ≠ 0.** The recycled `BR·BR·prepVec0Two(per-bit physical kicks, ΦEH 1)` pre-QFT state does NOT
  equal the fused `flatControlBitReverse·permState(cosetBandSwap)·fold·init` pre-QFT state:
  δ_phys ≈ 0.55–0.71 across parameter cases, while the POSITIVE CONTROL (ideal gadget both sides,
  same pipeline/endianness/adapters) is **exactly 0.0** — the pipeline mirror is right; the physical
  identity is false.
- **Why §4's "numerically δ = 0" was wrong (two stacked artifacts):** the prior check
  (`validate_windowed_kick_interface.py` (A-physical), :447-518) compared per-bit-controlled vs
  per-bit-controlled with regrouped loops — the SAME operator sequence, trivially 0.0 — and never
  modeled the per-window unconditional fold; AND its `phys_multiply_matrix` garbage model was
  offset-preserving + multiplier-independent (compositional by construction). Reproduced in the new
  script: OLD comparison 0.0; RIGHT comparison under the OLD model already 0.61–0.79.
- **Structural causes (each isolated numerically):**
  (P1) the fused fold fires every window UNCONDITIONALLY — a digit-0 window applies the
  multiply-by-1 physical pass, which is NOT the identity on the band (wrap deviation ~0.5-0.7 at toy
  params); a controlled per-bit kick's |0⟩-branch is the EXACT identity (`pkA_phys_hA0`). On the
  all-zero exponent branch the fused applies every pass and the recycled applies nothing — δ > 0 for
  EVERY control-structured kick family at every scale.
  (P2) slice factoring `Pass(V) = ∏_b Pass(2^b)^{V_b}` holds off-bad (K1v value level) but FAILS on
  the wrap-bad set.  (P3) fused y-windows-first vs recycled x-kicks-first commutes ideally, NOT
  physically.  (T1) NO-GO: even allowing |0⟩-branch-active block-diagonal per-bit kicks, the
  solvability condition `Pass(0)⁻¹Pass(1) = Pass(2)⁻¹Pass(3)` fails (257/554 domain mismatches,
  maps injective) — NO per-bit kick family whatsoever reproduces the fused fold.
- **`pkA_phys` defect sharpened:** the literally-defined body reads its window digit from ΦEH's
  |0…0⟩ scratch ⇒ `windowV w 0 k = 0` ⇒ it multiplies by `g^0 = 1` (value-vacuous) while STILL
  injecting wrap deviation. Its `hA1` as stated is unsatisfiable, not merely unproven.
- **Paper cross-check (both ways):** consistent. `estimate_costs.py:174` has deviation ∝
  `inner_loop_count·piece_count` (number of multiplies), and exponent-windowing REDUCES it; per-bit ≠
  per-window deviation is the paper's own accounting. Fig 2 / main.tex:1012-1016: the paper's
  recycled schedule is per-WINDOW unconditional lookup-multiply (address = the phased window qubits);
  the per-bit controlled-kick schedule is the paper's REFERENCE (pre-windowing) construction
  (main.tex:508-511). The Lean per-bit recycled object is the reference schedule on the exponent axis
  with windowed multiplication internals — its honest deviation ledger is per-BIT.

**HONEST CLOSING (replaces the §4 δ=0 plan):** discharge P2's gap with a CONCRETE PROVEN bound, not
an identity — per-bit kicks `pkUnit` (X-preload the gadget's own exponent wire to digit 1 ⇒ genuine
multiply by `g^{2^k}`), per-kick `pmDist ≤ √(4·(2·mulNumWin/2^cm))` via the one-pass lemma
(EHMulTwoCoset.lean:1648, indicator coefficients), telescope over the (A+B) kicks, and the DIRECT
capstone `1/8 − 2·(A+B)·√(4·(2·mulNumWin/2^cm)) ≤ Σ_good (recycled marginal)` on the literal circuit
with concrete kicks, resting on EHNoWrap + params only (no free δ, no abstract kick interface; the
ideal ≥ 1/8 core reused from `recycledEH_success_ideal`). The ε_rec counts BITS not windows — an
honest, paper-consistent divergence (the per-window-faithful recycled schedule = the interleaved
circuit remains a NAMED seam; closing it needs a wexp-wide window-register object, not per-bit kicks).

### 7a. Lean files LANDED for the honest closing (all verified first-hand this session)

All exit 0 under `lake env lean`, every `#verify_clean` ACCEPTS, axioms ⊆ {propext, Quot.sound,
Classical.choice}; `RecycledEHUnitKick` additionally confirmed by a from-scratch `lake build` (exit 0,
no sorryAx). **An agent overclaimed the unit-kick file green when the build actually REJECTED it on
sorryAx (a hidden elaboration error, not a literal `sorry`); it was caught by building first-hand,
diagnosed (an `omega`-on-variable-divisor quirk + the `expTopIdxVMul` vs reducible-`workT` dim-spelling
HMul-instance friction), and fixed. Lesson: never trust "N ACCEPTS" from a `lake env lean` tail — a
clean `lake build` is the axiom-honest check.**

- `RecycledEHIdealSigmaBound.lean` (17 ✓) — `idealSigma` (def = the literal RHS of
  `recycled_preQFT_form`, i.e. the state the recycled circuit produces under IDEAL kicks) +
  `idealSigma_good_sum_ge_eighth` (`1/8 ≤ Σ_good prob_partial_meas |x⟩ (QFT·idealSigma)`, NO ε, NO kick
  hypotheses, EHNoWrap+params only — extracted by replaying the post-pre-QFT segment of
  `recycledEH_success_ideal`) + `pmNorm_qft_idealSigma_le_one` + `recycledEH_hnRq_discharged` (the exact
  normalization inputs the summed weld needs).
- `RecycledEHUnitKick.lean` (19 ✓) — `bodyUnit` / `pkUnit` (the CONCRETE unit-digit kick: X-preload the
  gadget's own first exponent wire to `1` so `windowV (fun _=>1) 1 0 = 1` ⇒ genuine `×M`, fixing the
  `pkA_phys` `g^0=1` value-vacuity), `pkUnit_wellTyped`, `pkUnit_hA0` (EXACT |0⟩-branch identity), and
  the KEYSTONE `bodyUnit_pmDist_le` : `pmDist (bodyUnit·ΦEH r) (ΦEH ((r·M)%N)) ≤ √(4·(2·mulNumWin/2^cm))`
  UNIFORM in r (via `ΦEH ↔ cosetBand` bridge + X-peel by `pmDist_matrix_unitary_invariant` + the one-pass
  two-coset bound at the indicator family). This is the per-kick R the telescope multiplies.
- `RecycledEHIdealGapCapstone.lean` (2 ✓) — `recycledEH_windowed_physical_success_idealGap`: on the
  LITERAL `recTwoRegFaithful A B t pkA pkB` circuit, `1/8 − 2·δ ≤ Σ_good (recycled record marginal)`,
  δ := `pmDist (recycled QFT state) (QFT·idealSigma)` a NAMED hypothesis. **This is the corrected
  replacement for old P2** (`1/8 − ε − 2δ`): a CLEAN 1/8 floor (no ε — the ideal ≥1/8 is exact) and a
  SINGLE ideal-QFT gap δ (not phiTwin's ε plus a free δ). Non-vacuity witness at weldWitnessRSA.

- `RecycledEHPerKickTelescope.lean` (11 ✓, confirmed by a from-scratch `lake build`, 8886 jobs, exit 0)
  — the δ-COLLAPSE. STEP 1: the CONCRETE per-window kick families `pkUnitA/pkUnitB` (`pkUnit` at
  `g^{2^k}` / `y_inv^{2^k}` and mod-N inverses), `_wellTyped`, `_hA0`, and the per-window body bounds
  `bodyUnitA/B_pmDist_le` (each `≤ R`, UNIFORM in r,k, reusing `bodyUnit_pmDist_le`) — all PROVEN. STEP
  4: `qft_pmDist_strip` — the ideal two-register QFT is PROVEN harmless (`pmDist (Q·Ψ)(Q·Ω)=pmDist Ψ Ω`
  via `pmDist_matrix_unitary_invariant` at `liftedTwoRegQFT_wellTyped`). CAPSTONE
  `recycledEH_windowed_physical_success_perKickGap` : `1/8 − 2·(A+B)·R ≤ Σ_good (recycled physical
  marginal)` on the LITERAL `recTwoRegFaithful … pkUnitA pkUnitB` circuit, EHNoWrap + params + `hAgg`.
  **The δ is now a CONCRETE constant `(A+B)·R`** (no free ε, no phiTwin, no free real δ), per-step `R`
  proven, QFT-harmlessness proven; the marginal is over the literal physical circuit at the concrete
  kicks. `lean_minimal_hypotheses` confirmed `params`, `hnw`, `hAgg` all load-bearing (not vacuous).
  Non-vacuity witness at weldWitnessRSA.

**THE ONE HONEST NAMED GAP (`hAgg`):** the aggregate pre-QFT telescope bound
`pmDist (BR·BR·prepVec0Two(pkUnitA,pkUnitB)(ΦEH 1)) idealSigma ≤ (A+B)·R` stays a NAMED HYPOTHESIS. It
is the standard hybrid-triangle aggregation of the PROVEN per-step `R` bounds (STEP 1) — but the
per-kick INTERTWINING (controlled-kick-on-entangled-superposition deviation ≤ per-step R, threaded
through `prepVec0Two`'s fold) has NO in-repo isometry bridge: the recycled prep engine
`prepFold_kick_action` (RecycledEHKickForm) demands EXACT control-1 semantics
`uc_eval(pk k)·|1⟩⊗Φr = |1⟩⊗Φ(step k r)`, which the PHYSICAL kicks satisfy only up to `pmDist ≤ R`.
Mechanizing `hAgg` = building that per-kick isometry bridge + orthonormal-record ℓ²-aggregation +
(A+B)-fold hybrid induction (~300-line new object, the hardest piece; the higher-tier prover was
rate-limited this session). Numerically validated (`validate_prep_reconciliation.py`: recycled
deviation ≤ (bit-count)·R, loose but valid). `hAgg` is the honest concrete-constant collapse of δ —
NOT faked; exposed as a hypothesis. At GE2021 paper params `cm ≈ log(n²·n_e)` makes `(A+B)·R ≪ 1/8`,
so the bound is non-vacuous there (same regime the paper's own `deviation_padding` needs).

---

## 8. ★★★ THE PAPER'S ~3n RECYCLED CIRCUIT — BUILT (2026-07-22 late session, after the "wrong object" rebuke)

**User rebuke corrected a real error:** the per-bit recycled object (§7 files) is NOT GE2021's circuit; the
paper's recycled Shor (Fig-2) is PER-WINDOW (window register + windowed lookup-multiply + semiclassical QFT +
wire-recycling). See memory [[ge2021-weld-paper-faithful-object-only]]. Two decisive discoveries followed:

1. **The faithful oracle+QFT+success object is ALREADY BUILT.** `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count`
   (EHMeasuredUnaryPCSCFused.lean:644) = the FUSED object: phiTwin's EXACT per-window windowed fold (~2.7e9
   Toffoli) + the Fig-2 semiclassical QFT `scTwoRegIQFT` (0 Toffoli), proving the FULL GE2021 success (1/8−ε
   separating mass) + canonical √-Toffoli count. Bridges: `scTwoRegIQFT_partialMeasDensity_eq`
   (EHMeasuredUnarySemiClassical.lean:159, ARBITRARY state), `phiTwin_marginal_eq_SC` (:282), `phiTwin_factor`/
   `phiPreQFT` (:249/:192). So per-bit was a wrong attempt at the ONLY remaining refinement: the literal ~3n
   WIRE-RECYCLING.

2. **The ~3n wire-recycling is marginal-neutral (validated) and the "obstruction" was a modeling artifact.**
   `scripts/validation/legacy/validate_recycling_deferred.py` (the DEFINITIVE numeric): interleaved recycled reads WITH
   cross-window feed-forward == fused (all-multiplies-then-one-coherent-QFT) to δ=9e-16 — checks (A) full-SC,
   (B) single-bit interleaved, (C) WINDOWED interleaved+cross-FF all δ<1e-15; negative control (NO cross-window
   FF) fires at δ≈0.09. An interim numeric (`validate_inc2_literal_recycled.py`) had wrongly claimed a "real
   obstruction" (δ≈0.07) — it OMITTED cross-window FF and compared vs a per-window block-diagonal ground truth;
   header now corrected. Matches deferred-measurement + Griffiths-Niu.

**THE LITERAL ~3n OBJECT — BUILT + VERIFIED first-hand (clean `lake build`), `FormalRV/Audit/GidneyEkera2021/RecycledEHInterleaved.lean`:**
- INC-1 (§0-§5): the skeleton + well-typedness + qubit count. `interleavedPerWindowRecycled`; the RECYCLING
  WIRING is the linchpin — ONE reused exponent slot, window position encoded in the MULTIPLIER `gSchedule j`
  (not the wire position), so the exponent register collapses to O(window). `interleavedPerWindowRecycled_exponentHeld_eq_oneWindow`.
- INC-2 (§6): the COMPLETED read. `interleavedPerWindowRecycledFF` = per window: windowPrepFF ; windowMulUFF j
  (the fused per-window multiply) ; crossWindowFF j (cross-window feed-forward from ALL earlier per-bit records,
  MSB-first, angle `-π/2^(expBitPos gap)`, `scCPhase`-folded) ; scIQFTAt (within-window read) ; windowRecyclePerBit j
  (per-bit record+reset). `interleavedDimFF = eBase + wEmax + nWin·wEmax`; QUANTUM-HELD width = `eBase + wEmax`
  (~3n; `interleavedPerWindowRecycledFF_quantumHeldWidth`); records are measured-out classical. Structure
  adversarially matched to `validate_recycling_deferred.py`.

**INC-3 (marginal = fused 1/8−ε, the deferred-measurement proof) — IN PROGRESS, `RecycledEHInterleavedDeferral.lean`:**
Architecture (surveyed): ~80% reuse of the existing deferral engine (`uComm_defers`, `h2foldAt`, `scIQFTAt_diag`,
`semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`, `semiClassical_measurement_deferral`) + ~360 new lines
(a multi-window MeasFixed-carrying induction). STAGE 1 landed the FOUNDATION: T1a
`crossWindowFF_coherent_under_measFixed` (GENUINELY PROVEN — the cross-window feed-forward becomes a coherent
unitary under the RecordsMeasFixed invariant, the survey's identified bottleneck; real fold-induction) + T1b
`scIQFTAt_diag_records` (the window read's diagonal == coherent offset-IQFT, direct `scIQFTAt_diag` reuse) +
`perWindowBody_crossWindow_coherent`. ★ HONEST: `perWindowStage_deferral_and_diag_of` is a `hcarry→hcarry`
PLACEHOLDER (the per-window diagonal integration is a NAMED hypothesis, NOT proven — deferred to STAGE 2).
REMAINING: STAGE 2 = the real per-window composition (T2, not the stub) + the multi-window `MeasFixed` induction
(Tier 3, ~150 lines, the hardest) + the fused bridge (Tier 4, reindex deferred circuit → `scTwoRegIQFT` marginal
→ `phiTwin_success` 1/8−ε). Then INC-4 capstone.

**HONESTY LEDGER (agents overclaimed/mis-concluded 4× on this object; all caught by first-hand clean builds):**
INC-1 header overclaimed cross-window FF (corrected); the "obstruction" numeric was a modeling artifact
(corrected + re-derived); T2 is a named-hypothesis stub (flagged). The GENUINELY-PROVEN pieces: the whole ~3n
object (def+typing+count), T1a (cross-window-FF coherentization), T1b. Every green claim re-verified with a
from-scratch `lake build` (catches hidden sorryAx), not the `lake env lean` tail.
