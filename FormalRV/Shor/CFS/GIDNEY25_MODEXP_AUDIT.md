# Gidney-2025 CFS modexp — honest verification status

> **STATUS UPDATE (2026-07-12) — see [`GIDNEY25_GAP_MAP.md`](GIDNEY25_GAP_MAP.md) for canonical status.**
> Two items below are now stale: (1) the **Efficiency** bullet ("the paper-efficient coherent oracle …
> is unbuilt") is superseded for the **semantic** layer — `ehCoherentModexpOracle2_seed_bridge`
> (`CombineExpBridgeCapstone.lean:121`, axioms `[]`) builds the polynomial coherent oracle and proves it
> equals the exponential EH SELECT on the seed, unconditionally; what remains is a *proven polynomial
> resource count* on that object (GAP 2). (2) The `## NOT VERIFIED` section banner is followed by
> several `— VERIFIED` items — the pure-state / post-IQFT / Born-marginal facts there **are** verified;
> only the **≥1/8 masked-QPE success** remains conditional (Gidney Assumption 2). Everything else in this
> note — deviation bounds, conditional success, the resource caveats — remains accurate and paper-faithful.

Scope of the welded-circuit modexp work in `Gidney25Modexp.lean`, `Gidney25ModexpExact.lean`,
`Gidney25ModexpUnitary.lean`, `Loop4Accumulate.lean`, `TruncatedDeviation.lean`,
`Gidney25DeviationBridge.lean`, and `Gidney25AssumptionBridge.lean`.  This note exists to prevent the
summaries from being read as "Gidney-2025's efficient modexp is verified end-to-end." It is **not**.

## ⇒ CURRENT TOP STATUS (cont. 84 — IDEAL EKERÅ-2023 LEMMA 1 CLOSED) — short & current; older narrative HISTORICAL below

**Canonical ROUTE (cont-84, FAITHFUL Ekerå-2023 τ-good; Lemma 1 now PROVEN):** ideal direct-plus EH distribution →
FAITHFUL Ekerå-2023 τ-good **Lemma 1 CLOSED** (`IdealLemma1TauPlus_closed`) + Lemma 2 (carried) → ideal two-factor
success → Gidney-A2 SUCCESS transfer → actual welded circuit.

**Canonical theorem:** `EHWeldedEndToEndTau.gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2Lclosed` (cont-86) — same
conclusion over `ehWeldedTauSuccessMass` (actual welded τ-good success ≥ `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ`
degraded by `(1−pDeviant)`, ∧ factor recovery), but **carries NEITHER `hL1`, `hL2`, NOR the cardinality bound `hcard`** —
Lemma 1 PROVEN by `IdealLemma1TauPlus_closed` (cont-84), Lemma 2 by `IdealLemma2BalancedPlus_closed` (cont-86) which
discharges the geometry-of-numbers `IdealBalancedCardBound` OUTRIGHT at the PAPER constant `m ≤ ℓ+Δ` (tight per-`a`
count `2B−g ≤ 2B`, union bound over `|a|<2^{(m-tE)-τ}`).  The ideal side is now FULLY internal; the ONLY remaining
hypotheses are the paper side conditions `1≤ℓ, 0<d<2^m, tE+τ≤m, m≤ℓ+Δ`, the A2 success transfer, and the factoring
data.  (cont-85 `..._L1L2closed` still takes `hcard`; cont-84 `..._L1closed` takes `hL2`; cont-81 `..._via_ideal_tau`
takes both.)  τ-DEPENDENT event (`IdealTauGoodPairPlus`, `2^{m+τ}`), REAL `L^τ(j)` t-balanced set
(`idealBalancedJPlus`).  All axiom-clean {propext, Classical.choice, Quot.sound}.

⚠ SUPERSEDED-FOR-AMPLIFICATION: `EHWeldedEndToEndIdeal.gidney25_welded_EH_end_to_end_via_ideal`(`_paper`/`_opt`) used
`EHGoodPairPlus` (τ-INDEPENDENT) for Lemma 1 — sound conditional plumbing, but its hypothesis is unsatisfiable for
large τ (cont-79).  Use the τ route above for amplification.

**Current carried assumptions (the ONLY residuals):**
1. `Gidney25A2SuccessTransferEHtau` — Gidney Assumption 2 at the SUCCESS-EVENT level:
   `(1−pDeviant)·idealTauPlusSuccessMass ≤ actual welded balanced good-mass` (paper l.789–814); the single
   ideal→actual bridge (Step-2-fork gap).  ⇒ **REDUCED cont-87 to a physically-aligned ideal-state overlap obligation**
   (`EHWeldedA2Transfer.lean`, all axiom-clean): all probability/stability algebra is discharged via the PROVEN
   `EventStability.eventProb_stable_of_overlap` (`A2_transfer_additive_of_overlap_generic`, ADDITIVE
   `ideal − 2√(2δ) ≤ actual`, no division; multiplicative corollary only under a positive `idealFloor`).  The
   ACTUAL-side event equality `hev_ψ` is now PROVEN (`ehWeldedTauSuccessMass_eq_eventProb`, the τ analogue of
   `ehWeldedGoodPairProbPlus_eq_eventProb`).  `Gidney25A2SuccessTransferEHtau_of_physIdeal_additive` leaves EXACTLY
   the physically-aligned ideal state on the REAL welded space `Fin(2^selectModexpDim)`: `φ` normalized, its
   τ-event Born mass `= idealTauPlusSuccessMass`, and overlap deficit `1 − Re⟨φ,ψ_actual⟩ ≤ δ` — the named
   `ehPhysIdealTauState` obligation (coherent modexp-uncomputation isometry + IQFT overlap transport, genuinely
   large; STOPPED here per the honest residual).  ⚠ The support-mismatched `ehEmbeddedIdealPlusState` is NOT used
   as the overlap witness.  [Good-pair-level variant: `Gidney25WeldedAssumption2EH`, grounded via
   `Gidney25ConservativeA2EH` + `Gidney25PaperAssumption2EH` (literal `maskProp+ε/maskProp`) + concrete quotient
   deficit `gidney25_EH_quotient_deficit_on_selectTruncEHModexpOf`.]
2. ✅ **FAITHFUL Ekerå-2023 Lemma 1 — CLOSED (cont-84), NO LONGER carried.**  `IdealLemma1TauPlus_closed ℓ m d τ
   balancedJ` (EHIdealEkeraLemma1Tail, verify_clean) PROVES `IdealLemma1TauPlus` for ANY `balancedJ` under `1≤ℓ,
   0<d<2^m` — both fields discharged.  ⇒ **PILLAR A + PILLAR B both landed.**  (A) EXACT UNIFORM MARGINAL
   `ehCircuitMeasProbPlus_firstReg_marginal_uniform : ∑_k ehCircuitMeasProbPlus ℓ m d j k = 1/2^{ℓ+m}` on the REAL Born
   object `qft2MeasProb` — reusable `FormalRV.QFT.TwoRegisterQFT.qft_parseval` (`∑_{k<2^b} normSq(∑_y C_y·qftKernel b y k)
   = 2^b·∑_y normSq(C_y)`, unnormalized kernel; roots-of-unity orthogonality) ∘ `ehFiber_reindexPlus` ∘ `ehTtotPlus`
   ∘ `ehInput` norm; `|qftKernel|=1` ⇒ j-independent ⇒ uniform; discharges `bal_pos` (marginal>0).  (B) TRIGAMMA TAIL
   `Lemma7TrigammaTail_closed` (`∑_{k:¬τ-good} 1/c² ≤ trigamma(2^τ)/2^{2m-1}` via injective floor-map coset reindex +
   `invSq_sum_le_trigamma` + `Summable.sum_le_tsum`; NO gcd/oddness on d) → cont-82 `IdealLemma1TauPlus_of_lemma7Tail`
   discharges `good_ratio`.  SIGN CONVENTION a THEOREM (cont-82 P0): `ehCircuitMeasProbPlus_eq_lemma7Expr` +
   `paperTauGoodPair_reflect_iff` (EVENT-level).  ⚠ 1702.00249 helpers `IdealLemma1Plus`/`badMassPlus` LEGACY.
3. ✅ **IDEAL Lemma 2 — FULLY PROVEN cont-86** (`IdealLemma2BalancedPlus_closed`, axiom-clean).  The geometry-of-numbers
   cardinality `IdealBalancedCardBound ℓ m τ Δ tE` (`ekeraBalancedFactor Δ tE τ · 2^{ℓ+m} ≤ |idealBalancedJPlus ℓ m tE τ|`)
   is now DISCHARGED (`IdealBalancedCardBound_closed`, `EHIdealEkeraLemma2Card.lean`) at the paper constant `m ≤ ℓ+Δ`.
   Chain: bad `j` ⟺ a short nonzero vector of `L^τ(j)` (`not_isTBalancedTauJ_iff`) ⇒ `a≠0`, `|a|<2^{(m-tE)-τ}`
   (`shortVector_*`, `bad_j_imp_exists_a`); the TIGHT per-`a` count `#{j:∃b,|a·j+b·2^{m+ℓ}|<2^{m-tE}} = 2B−g ≤ 2B`
   (`perA_residue_count_le`, via the classical linear-congruence fibre count `congr_fibre_count` = gcd·[gcd∣y] and the
   power-of-two window count `window_multiples_count` = 2(B/g)−1); union bound over the a-range (`bad_card_le`
   ≤ 2^{2m-2(tE-1)-τ}); then `#balanced = 2^{ℓ+m}−#bad ≥ ekeraBalancedFactor·2^{ℓ+m}` under `m≤ℓ+Δ`.  Since the marginal
   is EXACT-uniform (`idealFirstRegMarginalPlus_eq`, cont-84), mass = `card/2^{ℓ+m}`; no probability wrapper.  **No longer
   a residual — the ONLY remaining ideal-side obligation is the A2 success transfer** (Step-2 fork, paper Assumption 2).
4. Standard side conditions: no-wrap `2^(ℓ+m)+2^ℓ·d ≤ r`, Assumption 1 (`SmallPrimeRNSModulusExists`), factoring
   data `d=p+q−2`, `N=p·q`.

⇒ τ-GOOD CORRECTION (cont-79/80, SUPERSEDES the WRONG cont-78 "no refactor" audit): `EHGoodPairPlus` (fixed
`2^{m-2}`) is NOT the Ekerå-2023 τ-good event.  The paper's τ-good (arXiv:2309.01754 Def 1) is
`|{dj+2^m·k}_{2^{m+ℓ}}| ≤ 2^{m+τ}` — threshold τ-DEPENDENT (widens with τ), so the conditional → 1 (matching
`ekeraGoodFactor τ → 1`).  FAITHFUL objects are now built in `EHIdealEkera2023.lean` (`IdealTauGoodPairPlus`,
`inLatticeTauJ`, `isTBalancedTauJ`, `idealBalancedJPlus`).  Paper source: `Library/2309.01754/README.md`,
`EH2023_DEFINITIONS.md`.  PAPER-shaped good-pair-level success transfer `Gidney25PaperA2SuccessTransferEH` (literal
`maskProp+ε/maskProp`) + `_paper`/`_opt`/`_nontrivial` remain (legacy-for-amplification).

**PROVEN (not assumed):** the ideal two-factor success decomposition `idealPlusEkeraSuccess_ge_of_decomposition`
(reusing `EkeraDLPSuccess.success_ge` on an ideal instance CONSTRUCTED from ideal marginals — no free
`EkeraDLPSuccess`); the **Lemma-1 algebraic+trigamma reduction** `idealCondGoodPlus_ge_of_badMassBound`; the ideal
marginal nonneg / good-mass ≤ measProb / `good+bad=marginal` / `measProb·condGood = goodMass`; the `≥1/8` direct-plus
group Born floor; the generic Cauchy–Schwarz event-stability mechanism; the quotient Leg-A deficit + concrete gate
grounding; classical factor recovery (`ekera_hastad_recovery`).

**NOT:** unconditional closure; resource counting.  ⚠ INTERMEDIATE/LEGACY — the cont-74 end-to-end
`EHWeldedEndToEnd.gidney25_welded_EH_end_to_end_under_Assumption2` carried actual `WeldedLemma1Plus`/`WeldedLemma2Plus`
on the TRUNCATED welded marginal (wrong long-term shape per cont-76/77) — SUPERSEDED by the ideal route above; the
actual-welded `WeldedLemma1Plus`/`WeldedLemma2Plus` are intermediate, not the desired final obligations.  ⚠ LEGACY:
`ehWeldedDirectPlusSemanticSuccess_under_A2` / `_legAWelded`, `WeldedDirectPlusMaskingA2`, `EHDegradationA2`, the
minus-convention `…concreteLegB` route.

---

## ⇒ HISTORICAL STATUS (cont. 60–73) — superseded narrative, kept for provenance only

(The banner below was the single source of truth up to cont. 60; MANY entries are now SUPERSEDED by the current
status above — see the ⚠ LEGACY markers and the cont. 71–74 corrections lower down.)

- **Leg B direct-plus GROUP Born floor: CLOSED under no-wrap.**  `EHDirectPlusNoWrapReindex.ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap`
  proves `1/8 ≤` the all-pair good event on the ACTUAL group oracle `ehCfsTarget = g^x·h^y mod N` (a genuine
  group-element two-register-QFT Born marginal), under the plus no-wrap window `2^(ℓ+m)+2^ℓ·d ≤ r`.
- **No free `ℝ` ideal probability on the main line.**  The old free `cfsIdealPlus`/`idealGoodProb` and the
  `Classical.choose`-partner (`kPair`) shapes are GONE; the main-line events are concrete all-pair sums.
- **`EHPlusMinusConventionBridge` is OFF-MAIN-LINE LEGACY** (auxiliary minus-target object; the main direct-plus
  line does not use it).  Anything named `…concreteLegB` / `ehMinusFibrePlusGoodPairProbBornAll` /
  `ehIdealGroupGoodProbBorn` is the older MINUS-convention auxiliary route — LEGACY, not the main path.
- **The main-line convention is DIRECT-PLUS** (Gidney25 `h = g^d`), matching `ehCfsTarget`, `EHGoodPairPlus`,
  `ehWeldedGoodPairProbPlus`.
- **END-TO-END CAPSTONE (cont. 61): `ehWeldedDirectPlusSemanticSuccess_under_A2` / `_legAWelded`** in
  `EHWeldedDirectPlusCapstone.lean` — concludes `(1 − (Sprop+εS))·(1/8) ≤ ehWeldedGoodPairProbPlus …` on the
  ACTUAL welded marginal (Born marginal of `uc_eval ehPeriodFindingCircuitBR`), composing (i) the proven `≥1/8`
  group Born floor, (ii) Leg A, (iii) the named `structure WeldedDirectPlusMaskingA2` (Assumption 2, whose
  `degradation` field literally mentions `ehWeldedGoodPairProbPlus`), (iv) the same syntactic welded object.
  `_legAWelded` makes Leg A LOAD-BEARING: `deficit`/`εS` are instantiated to the actual Leg-A overlap deficit
  (`ehWeldedCanonicalDeficit`) and `deficit ≤ εS` is DISCHARGED internally by the proven
  `ehWeldedLinearDeficit_canonical` (grounded in the real gate deviation) — the `ε/S` trade is now a THEOREM,
  not a free real.
- **NARROWED to the SMALLEST residual assumption (cont. 62, P5):** `ehWeldedDirectPlusSemanticSuccess_transferOnly`
  reaches the actual welded event with `(1 − ε/S)·(1/8)` where `pDeviant` is PROVEN equal to the Leg-A deficit
  (`≤ ε/S`, via `ehWeldedCanonicalDeficit_le_of_legA`), so the ONLY empirical field is `EHDegradationA2.transfer`
  (window-fidelity ⇒ event floor).  A GENERIC, unconditional finite-dim event-stability lemma is now proved
  (`EHEventStability.eventProb_stable`: `∑‖ψ−φ‖²≤η ⇒ eventProb φ ≥ eventProb ψ − 2√η`, Cauchy–Schwarz).
- **⇒ THE GAP IS A COMMON-HILBERT EMBEDDING TASK, NOT EMPIRICAL (cont. 63, corrected).**  BOTH events ARE
  `EventStability.eventProb E ψ = ∑_{i : dec i ∈ Good} ‖ψ i‖²` (decoder marginals; `decoderGoodProb_eq_eventProb`).
  The only obstruction is that the ideal event's dimension is `bits` (group register) while the welded event's is
  `selectModexpDim` (full modexp ancillas `3·accBits+7` + scratch `w·numWin` + mask).  So the last step is a
  common-Hilbert EMBEDDING/isometry, NOT an empirical assumption.
- **★★★ HDEG-FREE ADDITIVE REDUCTION PROVED (`EHCommonHilbertBridge.lean`):**
  `ehWeldedDirectPlusSemanticSuccess_additive_of_commonHilbert` — GIVEN a common-Hilbert state pair `ψ` (actual
  welded) `φ` (embedded ideal) on `Fin Dw`, an `ℓ²` distance `∑‖ψ−φ‖²≤η`, and the two event-equalities
  (`eventProb E ψ = ehWeldedGoodPairProbPlus`, `eventProb E φ = ehGroupPlusGoodPairProbBornAll`), concludes
  `1/8 − 2√η ≤ ehWeldedGoodPairProbPlus` — with NO `EHDegradationA2.transfer`, NO empirical assumption (`2√η` is
  Cauchy–Schwarz slack from the proven `EventStability.eventProb_stable`).  This REPLACES the empirical multiplicative
  `transfer` with a DERIVED additive bound, reducing the gap to a GEOMETRIC obligation: construct the ancilla-clean
  embedded state `φ` on `Fin(2^selectModexpDim)` and prove `hIdealEq` (its welded-decoder two-register marginal
  equals `ehGroupPlusGoodPairProbBornAll`) + `hdist` (from Leg A via `pmDist_matrix_unitary_invariant`).  That
  embedding is CONSTRUCTIBLE (infra: `bandEmbed2At`, `pmDist_matrix_unitary_invariant`), a focused sprint — NOT
  conceptually open, NOT Gidney's heuristic.
- **P7:** `ehWeldedCanonicalDeficit_nonneg` (`0 ≤ deficit`, each per-branch `(W−dist)/W ∈ [0,1]`) — the pinned
  `pDeviant` is a genuine `[0, ε/S]` probability.
- **★★★ ACTUAL-SIDE DISCHARGED ON THE REAL WELDED HILBERT SPACE (cont. 64):** `ehWeldedGoodPairProbPlus_eq_eventProb`
  proves `ehWeldedGoodPairProbPlus = EventStability.eventProb (ehWeldedGoodPairEvent) (ehWeldedActualState)` on
  `Fin(2^selectModexpDim)` — the CONCRETE actual welded state + event set, via the pair-reindex
  (`ehWeldedPairMap_injective` + `ehWeldedPairImage_sum` + `decoderGoodProb_eq_eventProb`).  The instantiated
  capstone `ehWeldedDirectPlusSemanticSuccess_additive_of_embedding` now has `Dw = 2^selectModexpDim` (CONCRETE,
  not abstract), `ψ = ehWeldedActualState` (CONCRETE), `E = ehWeldedGoodPairEvent` (CONCRETE), `hActualEq`
  DISCHARGED — the ONLY remaining hypotheses are the embedded ideal `φ`, `hφnorm`/`hψnorm`, `hdist`, and
  `hIdealEq`.  Concludes `1/8 − 2√η ≤ ehWeldedGoodPairProbPlus`, hdeg-free.
- **`hψnorm` DISCHARGED + normalized capstone (cont. 65):** `ehWeldedActualState_normSq_eq_one` (via
  `ehPeriodFindingCircuitBR_postIQFT_normSq_one` — the welded circuit is unitary, uniform input normalized +
  `ehUniformAmp_normSq_sum`) proves the concrete actual welded state is a UNIT vector.
  `ehWeldedDirectPlusSemanticSuccess_additive_of_embedding_normalized` discharges `hψnorm` from the welded
  circuit hyps, so the instantiated capstone now carries ONLY `φ`, `hφnorm`, `hdist`, `hIdealEq`.  (Also fixed the
  unused-`t` warning in `ehWeldedGoodPairEvent`; the file is warning-free.)
- **★★★ EMBEDDED IDEAL STATE CONSTRUCTED + `hIdealEq` DISCHARGED (cont. 66, `EHEmbeddedIdealPlus.lean`, 14
  `#verify_clean`, warning-free):**  The embedded ideal direct-plus state `ehEmbeddedIdealPlusState` is a CONCRETE
  vector on the REAL welded space `Fin(2^selectModexpDim)`, built by the `ehOverwriteTwo` bit-packing `embed
  (j,k,z)` (writes `(j,k)` into the two exponent windows, `z:Fin(2^bits)` into the disjoint slot
  `[gid+2ℓ+m, gid+2ℓ+m+bits)`; needs only `bits ≤ 2ℓ+m`), with amplitude the ideal `fiberCtrl` amplitude
  `A(j,k,z)`.  KEY: since `φ` is an ABSTRACT ideal state (not the physical circuit), `z` goes in any disjoint slot —
  SIDESTEPPING the physical footprint identification (that only bites for `hdist`).  Proven: `embed_decode_pair`
  (`ehRawPairVal(embed j k z) = j+2^(ℓ+m)·k`), `embed_injective`, `embed_mem_event_iff`, `ehEmbeddedIdealPlusState_normSq`
  (single-amplitude collapse), and ★ `ehEmbeddedIdealPlus_hIdealEq` — a GENUINE reindex (sum_comm + injective
  single-term selection + event-membership↔good) proving `eventProb (ehWeldedGoodPairEvent) ehEmbeddedIdealPlusState
  = ehGroupPlusGoodPairProbBornAll`.  `hφnorm` DISCHARGED via `ehEmbeddedIdealPlus_totalNorm` (`∑‖φ‖² = ∑
  groupFibreSumPlus`) modulo the scalar `hgroupTotal : ∑ groupFibreSumPlus ≤ 1`.  The instantiated capstone
  `ehWeldedDirectPlusSemanticSuccess_additive_eventWitnessOnly` (⚠ RENAMED cont. 68 to prevent misuse —
  `ehEmbeddedIdealPlusState` is `hIdealEq`-ONLY, support-mismatched; its `hdist` must NOT be proved) concludes
  `1/8 − 2√η ≤ ehWeldedGoodPairProbPlus` with CONCRETE `φ`, `hIdealEq`+`hφnorm` DISCHARGED — NO free `φ`, NO free
  event equalities, NO `transfer`.  The `bits ≤ 2ℓ+m` hyp is now the NAMED contract `EHGroupWidthFitsExponentTail`.
- **★★★ `hgroupTotal` DISCHARGED (cont. 67, `EHGroupFibreTotal.lean`, 5 `#verify_clean`):**  `groupFibreSumPlus_total_eq_one`
  / `_le_one` — `∑_{j,k} groupFibreSumPlus ℓ m g h N bits j k = 1` — proved via the full QFT normalization chain:
  `prob_partial_meas_control_total` (control-basis completeness, from `prob_partial_meas_basis_eq` + `sum_jointIdx_eq`
  bijection) → `sum_normSq_uc_eval_preserved` (QFT unitary) → `twoRegOracleState_normSq_eq` (`= ∑‖c‖²` via
  `oracleIdx_inj`) → `ehInput_normSq_range_sum` (`= 1`).  The instantiated capstone now discharges `hφnorm`
  INTERNALLY (via `groupFibreSumPlus_total_le_one`), so it carries ONLY `hdist` + `hbitsfit`.
- **⚠ NAMING HONESTY (cont. 67):** `ehEmbeddedIdealPlusState` is documented as an `hIdealEq`-ONLY event witness
  (ideal `z` in the scratch tail, Gidney data prefix zero) — SUPPORT-MISMATCHED with the physical
  `ehWeldedActualState` (which carries the masked readout in the data prefix).  So `hdist` is NOT dischargeable
  against this witness; the capstone docstring flags this and points to Route A (physically-aligned ideal state)
  or Route B (event-preserving isometry) as the legitimate `hdist` routes.
- **⇒ CORRECTED ROUTE (cont. 69, reviewer): the distance is MASKED-WINDOW OVERLAP, NOT basis difference.**
  ⚠ RETRACTION of the cont.-68 "MISSING-2 bit-count distance": that was UNSOUND — distinct computational basis
  states are ORTHOGONAL (`‖|a⟩−|b⟩‖² = 2` for any `a≠b`, regardless of numeric/`modDev` closeness), so an
  exact-oracle-vs-truncated basis difference gives overlap 0 / deficit 1, useless.  The paper's closeness is the
  OVERLAP of MASKED WINDOWS.  KEY: the actual welded state `ehWeldedActualState` is ALREADY masked — the `s`-sum
  over `[0,W)` (mask offset) makes the target readout a WINDOW superposition `[truncReadout, truncReadout+W)`, not a
  basis state (`selectTruncEHModexpOf_seed_readout`: readout `= s + truncCleanReadout`).  So actual vs ideal are
  BOTH width-`W` window superpositions offset by `dist(exact, trunc)`, with overlap `(W−dist)/W` — exactly
  `masked_amplitude_identity_dist` / `ehGlobalOverlapGen_re_eq`, and the deficit `1 − Re(overlap)/M ≤ ε/S` is
  `ehWeldedLinearDeficit_canonical` (Leg A).  The proven `EventStability.eventProb_stable_of_overlap` consumes this
  deficit directly (`1 − Re⟪ψ,φ⟫ ≤ δ ⇒ eventProb φ ≥ eventProb ψ − 2√(2δ)`).  ★ The mechanism-correct REDUCTION
  `ehWeldedDirectPlusSemanticSuccess_additive_of_overlap` (`EHCommonHilbertBridge`, `#verify_clean`) is now PROVED:
  it takes the OVERLAP DEFICIT `1 − Re⟪φ,ψ⟫ ≤ δ` (Leg-A shape) — NOT an `ℓ²` distance — plus the two event
  equalities, and concludes `1/8 − 2√(2δ) ≤ ehWeldedGoodPairProbPlus`.  This REPLACES the retracted ℓ²-distance
  reduction with the sound overlap route.
- **⚠ EXACT-ORACLE-in-TRUNCATED-FOOTPRINT NEEDS A WIDTH FIT (sanity):** writing the exact `ehCfsTarget < N` into the
  truncated target footprint requires `ehCfsTarget + W ≤ 2^(accBits+1)` (or `N ≤ 2^(accBits+1)`), which is LIKELY
  FALSE for paper-efficient (truncated `accBits = f`) parameters.  So a syntactic exact EH oracle (built from
  `CoherentSelectModexp.selectModexpBody` / `fixedExpFullWidthExact_correct`) would be `fullWidthExact` — NOT the
  paper-efficient route.  The paper-efficient bridge does NOT need an exact basis-output oracle; it needs the
  masked-window overlap on the ACTUAL truncated circuit.
- **⇒ MASK-DOMAIN SCALING AUDIT (cont. 70, the anti-cheating gate — reviewer's Step 1).  RESULT: GENUINE
  QUOTIENT-vs-N-SPACE MISMATCH; STOP with the named scaling lemma (no wrapper).**  Verified defs:
  `winFin D a W = {x : a ≤ x < a+W}` (CONTIGUOUS window, step 1).  The CIRCUIT masked state: target register is
  `accBits+1` bits holding `gidney_target_val = s + truncCleanReadout` in QUOTIENT space (`truncCleanReadout + W ≤
  N/2^t`); its mask window `[truncCleanReadout, truncCleanReadout+W)` is contiguous with step 1 in `s`, at the
  `N≫t` scale.  LEG A (`ehWeldedLinearDeficit_canonical`) compares in `D = N` (N-SPACE): `base = ehCfsTarget`
  (FULL precision, up to `N`), `actualBase = gidney_target_val·2^t` (lifted), contiguous window `W` (`S·N ≤ W`),
  `dist = |ehCfsTarget − gidney·2^t|` (the `modDev` deviation).  **Three concrete mismatches:** (a) `ehCfsTarget`
  can be up to `N` but the register is only `accBits+1` bits (`< N/2^t`) — the full ideal target does NOT FIT
  (needs `N ≤ 2^(accBits+1)`, FALSE for truncated `accBits=f`); (b) lifting the circuit's quotient window `·2^t`
  gives a STRIDED N-space set `{(truncCleanReadout+s)·2^t}` (step `2^t`), NOT Leg A's contiguous `[gidney·2^t, +W)`;
  (c) Leg A's N-space `dist` ≠ the circuit's quotient `dist` (differ by `~2^t`).  So `ehGlobalOverlapGen` is a
  HAND-BUILT N-space idealization that is NOT the circuit's actual (quotient-register) masked-state overlap; the
  full-state overlap bridge to Leg A CANNOT be closed as-is.
  - **SMALLEST NAMED MISSING SCALING LEMMA:** a QUOTIENT-SPACE masked-window deficit matching the circuit —
    `ehWeldedLinearDeficit_canonical_quotient : 1 − Re(ehGlobalOverlapGen (N/2^t) M (fun e => ehCfsTarget≫t) (fun e
    => truncCleanReadout) W).re / M ≤ ε/S`, i.e. Leg A restated with `D = N≫t`, `base = ehCfsTarget / 2^t`,
    `actualBase = truncCleanReadout` (the actual register value, UN-lifted), contiguous window `W` in quotient
    space — plus the deviation bound `modDev (N≫t) (ehCfsTarget≫t) truncCleanReadout ≤ …` in QUOTIENT space
    (from `selectTruncEHModexpOf_seed_deviation_global` reindexed to `N≫t`).  This matches the circuit's actual
    register masked window and is the correct input to the full-state overlap bridge.  Building it requires the
    quotient-space deviation theorem (the current one is N-space `·2^t`); a genuine reindex, deferred — NOT a
    wrapper.  MASK-SCALING RESULT reported: circuit is QUOTIENT-space (`N≫t`); Leg A is N-space with a `·2^t`
    lift; NO proved reindex between them yet.
- **⇒ FORK VERDICT (cont. 71, workflow-mapped + Leg-B-injectivity-grounded): QUOTIENTING BREAKS LEG B — quotient
  Leg A and exact-fibre Leg B are in GENUINE TENSION; STOP, need richer embedding (reviewer Step-2 stop condition).**
  - **Step 1 (quotient Leg A): CLOSEABLE.**  `ehGlobalLinearDeficit_le` is TARGET-GENERIC (opaque `base/actualBase :
    Fin M → ℕ`; hyps are geometric), so it reuses verbatim at `D := N/2^t`, `base_Q = ehCfsTarget/2^t`, `actualBase_Q
    = truncCleanReadout` (the actual register value, un-lifted).  The ONLY new obligation — the honest floor-division
    rounding — is now PROVED: ★ `natDist_div_reindex : Nat.dist (a/2^t) b ≤ Nat.dist a (b·2^t)/2^t + 1`
    (`EHQuotientScale.lean`, `#verify_clean`, axioms `{propext, Quot.sound}`); the `+1` is the honest slack (`= 0`
    iff `2^t ∣ a`), absorbed by `hdistN`/`hmask` exactly as the N-space `+A·2^t` term is.  (LINEAR `Nat.dist`, the
    object masking actually uses — NOT the retracted modular/bit-count distance.)
  - **Step 2 (Leg B under quotient): BLOCKED BY NON-INJECTIVITY (analysis verdict, NOT a formalized counterexample).**
    The `≥1/8` floor (`ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap`) sits on
    `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap`'s `Finset.sum_image` injectivity, discharged by
    `gpow_mod_eq_injective_on_residues_of_minimal` (`e ↦ g^e mod N` injective on `e < r`).  The quotiented target
    `idealQ(e) = (g^e mod N)≫t` is NOT injective in `e` (residues whose group elements share a `2^t`-block merge),
    so THAT proof path does not apply.  ⚠ This is an ANALYSIS verdict (the existing floor proof is blocked), NOT a
    proved Lean counterexample that the quotient floor is `< 1/8`.  Either way, **Leg B needs the EXACT unquotiented
    fibre**; you cannot pick one ideal-target scale satisfying both legs.
  - **THE RESOLUTION (corrected — PRE-IQFT comparison, NOT a post-IQFT `U`):** ⚠ RETRACTION of the cont.-71 "post-IQFT
    isometry `U` reconstructs exact fibres from the quotient readout" — that is architecturally WRONG: after the IQFT
    the exponent data `(x,y)` is gone, so no post-IQFT unitary can recover exact fibres from the quotient readout.
    The correct route: build the common-Hilbert comparison BEFORE the IQFT, where `(x,y,s)` are still explicit —
    `ψ_pre_actual` (real welded post-oracle, quotient target window `truncBase+s`) and `φ_pre_ideal` (same `(x,y,s)`
    amplitude/layout, ideal target for exact-fibre Leg B) — prove `1 − Re⟪φ_pre, ψ_pre⟫ ≤ δ_Q` via the Q-space masked
    overlap, then TRANSPORT through the SHARED syntactic suffix `Suffix = bitReverseX ; bitReverseY ; twoRegQFT` by
    unitarity (`pmDist_matrix_unitary_invariant` / `sum_normSq_uc_eval_preserved`), with `Suffix ψ_pre_actual =
    ehWeldedActualState`.  Then the ideal event equality (`eventProb … φ_post = ehGroupPlusGoodPairProbBornAll`,
    exact-fibre) feeds `ehWeldedDirectPlusSemanticSuccess_additive_of_overlap` (proved).  ⚠ ANTI-CHEAT GATE (open):
    `φ_pre_ideal` must EITHER store exact `g^{x+d·y} mod N` fibre info injectively in a disjoint slot, OR its quotient
    target must still yield the `≥1/8` post-QFT floor — the latter is the very thing Step 2 blocks, so exact-fibre
    storage is required, and the scale reconciliation between exact-fibre `φ` and quotient-register `ψ` is the genuine
    remaining crux.  No `U`-hand-wave.
  - No resource counting.  ⚠ Do NOT quotient the ideal (breaks Leg B), do NOT compare after IQFT, do NOT use
    per-basis/bit-count distance, do NOT assume the circuit window equals the old N-space window.  And
    `EHGroupWidthFitsExponentTail`.

- **⇒ CANONICAL CONDITIONAL SEMANTIC CAPSTONE (cont. 73): `gidney25_welded_EH_semantic_success_under_Assumption2`
  (`EHWeldedAssumption2.lean`, `#verify_clean`).**  The paper-faithful endpoint after the fork: under ONE named
  assumption `Gidney25WeldedAssumption2EH` (Gidney's Assumption 2, masked measurement stability), the actual welded
  good-pair probability on the EXACT syntactic circuit `ehPeriodFindingCircuitBR` / oracle `selectTruncEHModexpOf`
  satisfies `1/8 − 2√(2·ε/S) ≤ ehWeldedGoodPairProbPlus …`.
  - The structure has ONE field `transfer` (NO free real probability, NO free ideal state): RHS is LITERALLY the
    actual welded good-pair prob; LHS is the PROVEN group ideal floor `ehGroupPlusGoodPairProbBornAll` degraded by
    the paper's `2√(2·ε/S)` (`pDeviant ≤ S+ε/S ≤ 2√ε`).
  - The capstone COMPOSES: the PROVEN `≥1/8` floor `ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap` (load-bearing).
  - `gidney25_A2_transfer_of_overlap` exhibits the transfer's honest content — it is EXACTLY what an overlap-form
    ideal (`hφnorm`, `hIdealEq`, `hov`) yields, LOAD-BEARING composing the PROVEN actual-side event equality
    `ehWeldedGoodPairProbPlus_eq_eventProb` + normalization `ehWeldedActualState_normSq_eq_one` +
    `eventProb_stable_of_overlap`.  The ONLY unprovable input is the existence of such an ideal close to the actual —
    the fork.  `gidney25_A2_epsilon_grounded_in_quotient_legA` grounds `ε/S` in the proved quotient Leg A.
  - ⚠ CONDITIONAL on `Gidney25WeldedAssumption2EH`.  NOT unconditional closure; does NOT license resource counting.
    This is the accepted "under Gidney Assumption 2" semantic endpoint unless/until the full truncated-state transfer
    is proved separately.
  - **LITERATURE STATUS (cont. 73 paper check, `Library/2505.15917/source/main.tex`): the paper ITSELF carries this
    as an assumption — so the conditional is paper-faithful, NOT a Lean shortcut.**  (1) l.789–792 explicitly labels
    it **"Assumption 2 (behavior of masked period finding)"**; l.784–785 concedes it is grounded in NUMERICS
    ("the numerics show the real case isn't exactly identical to the randomized case… close enough"), Fig. 6.  (2)
    The `P_deviant ≤ S + ε/S ⟹ ≤ 2√ε` step (l.796–815, `S=√ε`) is a HEURISTIC derivation, not a theorem; the
    `1−|⟨ψ₁|ψ̃₁⟩|² ≤ ε/S` infidelity (eq:max-infidelity, l.496–506) is a geometric range-offset argument.  (3) The
    abstract `2√ε` deviation→trace-distance bound IS proven — but in Gidney 2019 (1905.08488, "approximate encoded
    permutations"), for encoded permutations, NOT wired to masked period finding; cited at l.453 only for masking.
    (4) NO Ekerå–Håstad citation for this specific transfer.  ⇒ VERDICT: keep `Gidney25WeldedAssumption2EH` as a
    carried assumption (matches the paper); the ONLY route to discharge it is a fresh truncated-state trace-distance
    proof (a 1905.08488-style argument specialized to the masked EH period-finding circuit) — a separate long proof,
    not plumbing.
  - **ADVERSARIAL VERIFICATION (cont. 73, 4-lens workflow + independent synthesis re-check): PASS — honest
    conditional capstone, NO soundness cheat, no fix needed.**  Confirmed: the `1/8` floor is over a NON-TRIVIAL
    event (`EHGoodPairPlus = |bmod(2^m·k − d·j, 2^(ℓ+m))| ≤ 2^(m-2)`, not `True`); the `transfer` bridges two
    structurally DISTINCT objects (group-element Born vs `uc_eval` welded state) so it is load-bearing/non-vacuous;
    the stability constant is the HONEST `2√(2δ)` (not the paper's optimistic `1−pDeviant`); event-equality +
    normalization are DISCHARGED (not assumed) inside `gidney25_A2_transfer_of_overlap`; the `ε`-grounding is
    quarantined (not wired into capstone soundness, honestly disclaimed); the large-`ε` vacuity regime is honest, not
    a soundness bug (no assignment makes assumption true + conclusion false).  All three theorems kernel-clean
    (`{propext, Classical.choice, Quot.sound}`), umbrella `8691` GREEN.

- **⇒ cont. 74 (reviewer P0–P3): stale-API fix + paper-shape bridge + concrete `ε` + END-TO-END. Umbrella `8693`
  GREEN, all `#verify_clean`, warning-free.**
  - **P0 (docs):** `FormalRV/Shor/CFS.lean` DIRECT-PLUS block now points to the canonical
    `gidney25_welded_EH_semantic_success_under_Assumption2`; `EHWeldedDirectPlusCapstone.…under_A2` /
    `WeldedDirectPlusMaskingA2` marked LEGACY.  The alignment row distinguishes the PROVEN generic mechanism from the
    assumed overlap input.
  - **P1 (paper-shape, `EHWeldedAssumption2.lean`):** `Gidney25PaperAssumption2EH` — the MULTIPLICATIVE paper shape
    (l.789–814): `0 ≤ pDeviant`, `pDeviant ≤ 2√(2·ε/S)`, `(1−pDeviant)·ideal ≤ actual`.  BRIDGE
    `…to_WeldedAssumption2EH` DERIVES the additive `Gidney25WeldedAssumption2EH.transfer` (via `pDeviant·ideal ≤
    pDeviant`, using the proven `ehGroupPlusGoodPairProbBornAll_le_one`).  So the additive form is now paper-faithful
    by DERIVATION, not by assertion.
  - **P2 (concrete `ε`, `EHQuotientDeficitConcrete.lean`):** the `modDev`→`Nat.dist` bridge
    (`natDist_eq_modDev_of_noWrap`: `modDev N a b = min(Nat.dist, N−Nat.dist)`, equal under no-wrap) +
    `gidney25_EH_quotient_deficit_on_selectTruncEHModexpOf` — the CONCRETE per-branch Q-distance
    `Nat.dist (ehCfsTarget/2^t) truncCleanReadout ≤ B/2^t + 1` on the REAL gate, CONSUMING
    `selectTruncEHModexpOf_seed_deviation_global` (modular) + `_seed_readout` (`s=0`) +
    `quotient_dist_from_Nspace_dev` (`+1` slack explicit).  Carries only the physical no-wrap witness.  Not a
    restatement.
  - **P3 (END-TO-END, `EHWeldedEndToEnd.lean`):** `gidney25_welded_EH_end_to_end_under_Assumption2` — on the exact
    welded circuit, under [Gidney A2] + [Ekerå Lemma-1/2 welded obligations] + [EH factoring data], the THREE
    conjuncts hold: (1) good-pair floor (cont-73 capstone); (2) Ekerå two-factor success via
    `ehWeldedEkeraSuccess_ge_of_decomposition` — instance CONSTRUCTED from the welded marginals (NO free
    `EkeraDLPSuccess`); (3) factor recovery via the PROVEN classical `ekera_hastad_recovery`.  The Lemma-1/2
    distributional obligations are NOT implied by the good-pair probability, so carried explicitly.  NO free real
    probability, NO arbitrary carried `EkeraDLPSuccess`, NO quotient ideal Born floor.  CONDITIONAL; NO resource
    counting.

- **⇒ cont. 75 (reviewer P0–P5): banner cleanup, LITERAL paper shape, named-structure refactor; the Ekerå L1/L2
  discharge (P2/P3) confirmed GENUINELY OPEN, blocked on STEP A. Umbrella `8693` GREEN, all `#verify_clean`.**
  - **P0:** the top banner is now short & current (cont-74 canonical theorem + the 4 current assumptions); cont.60–73
    narrative relabeled HISTORICAL.
  - **P1 (paper shape):** RENAMED the `2√(2ε/S)` structure to `Gidney25ConservativeA2EH` (documented Lean-side
    conservative, NOT the literal paper formula).  Added the LITERAL `Gidney25PaperAssumption2EH`
    (`pDeviant ≤ maskProp + ε/maskProp`) + `paperDeviant_opt` (`√ε + ε/√ε = 2√ε`, the paper's `maskProp=√ε`
    optimization) + `Gidney25PaperAssumption2EH.to_Conservative` bridge with EXPLICIT parameter translation.
  - **P4:** `WeldedLemma1Plus`/`WeldedLemma2Plus` already exist; `gidney25_welded_EH_end_to_end_under_Assumption2`
    refactored to take `hL1`/`hL2` (+ `hbal_sub`) instead of 4 raw hyps.
  - **P5:** conjunct (3) `ekera_hastad_recovery` is documented as DETERMINISTIC recovery from KNOWN `d`; the
    sampled-measurement→`d` postprocessing is conjunct (2)'s Ekerå success quantity (conditional on L1/L2).
  - **⇒ P2/P3 VERDICT (5-agent investigation + cont-76 reviewer correction): welded L1 and L2 are GENUINELY OPEN.**
    ⚠ CORRECTION (cont. 76): the cont-75 blocker `ehWeldedTwoRegMarginal_eq_short_dlp_dist` (actual truncated/masked
    welded marginal = ideal short-DLP distribution) is FALSE as stated — if the actual masked marginal equalled the
    ideal distribution, Gidney Assumption 2 would be unnecessary.  The blocker SPLITS into TWO separate targets:
    (i) **IdealStepAPlus** — the EXACT direct-plus group/EH Born marginal (`ehCircuitMeasProbPlus`/`groupFibreSumPlus`)
    equals the canonical short-DLP distribution `short_dlp_measurement_dist` (TRUE on the ideal, no truncation);
    (ii) **A2Transfer** — the ideal short-DLP success EVENT transfers to the actual welded truncated/masked circuit
    with Gidney's `pDeviant` loss.  Prove the Ekerå distributional lemmas (L1/L2) on the IDEAL exact distribution
    (where they hold and are provable), then move success to the welded circuit via A2 — do NOT prove L1/L2 directly
    on the truncated/masked welded marginal.  `balancedJ` must become a concrete `def ekeraBalancedJ` (no free
    `Finset`).  ⚠ The per-pair PEAK floor `2^{−(nx+ny+2)}` is provably INCOMMENSURABLE with `ekeraGoodFactor τ ≈
    1−O(1/2^τ)` — does NOT close Lemma 1 (existing `ehWeldedGoodRatio_ge_peak_of_bridge` is a "helper only"), use the
    Ekerå-Lemma-1/trigamma path.  Existing balanced-lattice infra (`count_good_pairs_lower_bound`) is a CARDINALITY,
    not a MEASURE — needs a per-outcome distribution bridge on the IDEAL distribution.  NOT faked via peak floor.

- **⇒ STEP-2 GATE RESULT (cont. 72): the masked-WINDOW overlap route has NO horn that closes BOTH legs for the
  dense-window regime Gidney's truncation targets — CONFIRMED numerically (a demo script of July 2026, removed on 2026-10-11).**  The
  reviewer's Step-2 gate offers exactly two placements of the ideal target; both break:
  - **Sub-option 1 — Q-space quotient ideal** (ideal `= ehCfsTarget≫t`, same Q-register as actual → Leg A clean via
    `ehWeldedLinearDeficit_canonical_quotient`): Leg B needs `e ↦ (g^e mod N)≫t` injective on `e<r`.  DEMO
    (`N=101, g=2, r=100, t=3`): `>>3` truncation maps 100 exponents onto **13** quotient values → **87 merges** →
    the `Finset.sum_image` injectivity in `groupFibreSumPlus_eq_…` has no analogue → floor path destroyed.  This
    makes the "blocked by non-injectivity" verdict CONCRETE for real params (still a demonstration, not a proved
    general Lean counterexample).
  - **Sub-option 2 — full-width exact ideal** (ideal `= g^e mod N`, contiguous `[exact, exact+W)` → Leg B fine): the
    actual masks at the TRUNCATED scale (`readout = s + truncCleanReadout`, `s` at the Q-LSB per
    `selectTruncEHModexpOf_seed_readout`), so lifted to full width the actual window is STRIDED
    `{trunc·2^t + s·2^t}`.  DEMO: its overlap with the contiguous exact window is `1/2^t = 0.125` (vs the clean
    `(W−2^t)/W = 0.50`) — TINY → the overlap route is dead.
  - **VERDICT: the genuine overlap `⟪exact-ideal | truncated-actual⟫` is NOT a `masked_amplitude_identity_dist`
    window object.**  It IS Gidney's analytical Assumption 2 (the truncated-modexp state is close to the exact in the
    good-event statistics).  What IS provable & DONE (cont. 72, `EHQuotientLegA.lean`, `#verify_clean`): the Q-space
    Leg A `ehWeldedLinearDeficit_canonical_quotient` (correct mask `S·(N/2^t) ≤ W`, NOT stale `S·N ≤ W`) and the
    honest rounding discharge `quotient_dist_from_Nspace_dev` (`Nat.dist ≤ B/2^t + 1`).  These close the LEG-A side
    honestly but do NOT bridge the fork.  The fork closes ONLY under a `2^t`-SEPARATION condition on the exact targets
    (then truncation stays injective, both legs hold) — and separation FAILS for the dense window, which is precisely
    WHY the paper needs masking (were separation to hold, masking would be unnecessary).  Honest options going
    forward: (a) CARRY the good-event overlap bound as a clearly-scoped named assumption (paper-faithful Assumption
    2), or (b) do the full truncated-modexp state analysis (large; may not reduce to window lemmas).  ⚠ Do NOT
    fabricate a window construction that silently picks one horn.

## ⇒ ALIGNMENT NOTE (paper ↔ Lean, cont. 61)

| Paper (2505.15917 `Library/2505.15917/source/main.tex`) | Lean | Status |
|---|---|---|
| Two-register EH/CFS target `g^x·h^y`, `h=g^d` (l.822–856) | `EHCfsTarget.ehCfsTarget`, `ehTargetPlus` | PROVED (group Born = integer circuit Born under no-wrap) |
| EH good-pair `≥1/8` per run (Lemma 7, 1702.00249) | `ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap` | PROVED on the group Born object |
| Masking window overlap `d/W ≤ ε/S` (l.496–506) | `ApproxPeriodFinding.infidelity_ratio_bound`, `MaskedAmplitude.masked_infidelity_sq_le`, Leg A `ehWeldedLinearDeficit_canonical` | PROVED (state-overlap deficit on the ACTUAL welded readouts) |
| **Masked measurement stability** (`pDeviant ≤ S+ε/S ≤ 2√ε`, l.789–814) | TWO SEPARATE PIECES: (i) the GENERIC mechanism `EventStability.eventProb_stable_of_overlap` (Cauchy–Schwarz) is PROVED; (ii) the SPECIFIC exact-vs-truncated good-event OVERLAP on the actual welded objects that it consumes is NOT proved — carried as the named `Gidney25WeldedAssumption2EH.transfer` field | (i) PROVED (generic). (ii) **CARRIED as the named paper-Assumption-2 transfer** — the Step-2 fork (cont. 72) shows this overlap is NOT a masked-window object, so it is genuinely assumed. |
| Assumption 1 — `Δ_N(L) < 2^{-f}` (l.346) | `Assumptions.SmallPrimeRNSModulusExists` | carried as named hypothesis |
⚠ DOC-DRIFT CORRECTION (cont. 73 — supersedes the cont.-72 correction, which was WRONG after the Step-2 fork).
The five honest facts, kept straight:
1. `ehWeldedLinearDeficit_canonical_quotient` (`EHQuotientLegA.lean`) is PROVED, and is ONLY **Leg A in quotient
   space** (`S·(N/2^t) ≤ W` mask; deficit `≤ ε/S` on hand-built masked-window states).  It is NOT the actual
   `uc_eval` overlap and does NOT by itself transfer the floor.
2. Quotient-ideal **Leg B is blocked by non-injectivity** — an ANALYSIS/DEMO verdict (the removed demo script:
   87/100 merges), NOT a formal Lean counterexample (none is proved).
3. The **exact-vs-truncated good-event transfer is NOT discharged** by any existing common-Hilbert / masked-window
   overlap theorem.  The Step-2 fork (cont. 72) proves neither horn (Q-space ideal / full-width exact) gives it.
4. The GENERIC event-stability mechanism `eventProb_stable_of_overlap` (Cauchy–Schwarz) IS proved and is NOT
   empirical.  The revived "**Assumption 2 is empirical/assumed**" language applies ONLY to the specific
   exact-vs-truncated overlap INPUT (the `transfer` field), NOT to the generic mechanism.
5. ⚠ Do NOT say the remaining gap is "just an embedding/isometry."  There is no known embedding that makes
   exact-fibre coherence (Leg B) and quotient-window overlap (Leg A) coexist; claiming one without proving that
   coexistence is the forbidden cheat.  `WeldedDirectPlusMaskingA2` / its `degradation` field is LEGACY (superseded
   by the sharper `Gidney25WeldedAssumption2EH`, whose single assumed field is exactly (3)).
What the main route now PROVES: the `≥1/8` floor on the actual group oracle, the `deficit ≤ ε/S` trade on the actual
welded circuit (Leg A), and the event-stability reduction; what REMAINS is the concrete embedding, not empiricism.

## The one welded gate

`gidney25ApproxModexp = (shiftGate accSpan residueFold) ; loop4Routed` — a single concrete `Gate`.
The residue fold reuses the verified windowed in-place modular multiplier; loop4Routed reuses the
verified Gidney controlled modular constant-adder (`controlledModAddConstGate`). It carries a
`Gate.applyNat` value, a `tcount`, and (via `uc_eval_toUCom_acts_on_basis`) a `uc_eval` unitary
action — all on the same object.

## VERIFIED (axiom-clean: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`admit`)

- **Level 1 — fixed-exponent, full-width, EXACT.**
  - `fixedExpFullWidthExact_correct`: for a FIXED `e`, `Q = L = ∏P`, exact CRT constants, the welded
    gate's output register decodes mod `N` to `g^e mod N`.
  - `fixedExpFullWidthExact_weld`: the same on the unitary layer — `uc_eval (Gate.toUCom dim gate)`
    maps the clean input basis state to the Boolean image, whose readout mod `N` is `g^e mod N`, with
    the exact `tcount` — three faces on one object.
- **Truncated read-out (structural).** `gidney25TruncModexp_readout`: with the paper's truncated
  constants `truncConst`/`truncSteps` and `accBits = f`, `Q = N≫t` (zero constants filtered via
  `maskedDotVal_filter_nonzero`), the welded gate reads out the paper's truncated `Ṽ =
  (∑ⱼ∑ₖ r_{j,k}·C_{j,k}) mod (N≫t)`.
- **Truncation deviation (abstract model).** `TruncatedDeviation.modDev_apprAccM`:
  `Δ_N(exactAccN, apprAccM≪t) ≤ A·2^t` (eq:deviated-sum) for the paper's actual accumulator model
  (pre-truncated addends, mod `N≫t`), conjecture-free.
- **Read-out ↔ paper accumulator bridge (welded circuit).** `Gidney25DeviationBridge`:
  `truncReadout_eq_apprAccM` proves the circuit's clean-seed truncated read-out `maskedDotVal …
  truncSteps` EQUALS `apprAccM paperAddend` (the `%(N≫t)` inside `truncConst` is absorbed by the
  accumulation's own mod, `add_mod_absorb`; the flatMap→range reindex is `flatMap_range_map_reindex`).
  `gidney25TruncModexp_readout_apprAccM` transports it onto the actual gate output, and
  `gidney25TruncModexp_deviation` gives the CONJECTURE-FREE `Δ_N(exactAccN paperAddend, Ṽ≪t) ≤ A·2^t`
  ON THE WELDED CIRCUIT read-out (`A = numP·bits`).  No `|e⟩`, no mask, no QPE.
- **Deviation from `g^e mod N` under explicit modulus-deviation (welded circuit, eq:deviated-sum-2).**
  `Gidney25DeviationBridge`: the exact-side gap `Δ_N(g^e mod N, exactAccN paperAddend)` is proved EQUAL
  to the mod-`L` wraparound `Δ_N(crtRawSum mod L, crtRawSum)` (`exactAccN_paperAddend_wrap`), and that
  wrap is BOUNDED by `A·Δ_N(L)` (`crtRawSum_wrap_le_modulus_dev`; `Δ_N(L) = modDev N L 0`).  Hence the
  CAPSTONE `gidney25TruncModexp_gexpN_deviation_of_modulus_dev`: `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) +
  A·2^t` ON THE WELDED GATE OUTPUT — the faithful eq:deviated-sum-2 numerator (main.tex:376), with
  `Δ_N(L)` EXPLICIT.  The wrap is NOT zero; Assumption 1 only BOUNDS `Δ_N(L)`, never asserted here.

## PARTIALLY VERIFIED — exponential exact coherent `|e⟩` SELECT (see below), efficient truncated/masked open

- **Coherent `|e⟩` SELECT oracle — EXPONENTIAL FULL-WIDTH EXACT variant VERIFIED.** `CoherentControl` /
  `CoherentSelect` / `CoherentSelectModexp`: `controlGate` (control an arbitrary `Gate` by a flag),
  the exponent-register equality guard `guardOn` (`guardOn_applyNat`: fires iff `decodeExp = targetE`),
  the multiplexer `selectGate` with fold-collapse `selectGate_applyNat_eq_branch`, and
  `selectModexp := selectGate … (fun e => gidney25ApproxModexp … e … (∏P) crtSteps)` — ONE syntactic
  `Gate` with a REAL superposed exponent register `[gidney25Dim, gidney25Dim+m)`.  `selectModexp_value`
  (output decodes mod `N` to `g^{e₀} mod N` when the register decodes to `e₀`), `selectModexp_uc_eval`
  (unitary lift), `selectModexp_tcount`, packaged in `cfs_coherentSelect_modexp_weld` (same-object
  value+unitary+resource).  **HONEST SCOPE:** this is the EXACT, FULL-WIDTH (`accBits ≳ len L`),
  CLEAN-seed, `2^m`-branch SELECT — resource is EXPONENTIAL in `m` (one welded branch per exponent,
  each `m`-fold controlled), NOT the paper-efficient oracle; it is a VALUE-oracle, not `ModMulImpl`,
  and is NOT connected to QPE/masked success.

- **TRUNCATED coherent `|e⟩` SELECT + masked-state support VERIFIED.**  `CoherentTruncSelectModexp` /
  `CoherentMaskedSelect`: `selectTruncModexp` = the coherent SELECT over the paper's `f`-bit TRUNCATED
  branch bodies (`accBits = f`, `Q = N≫t`, filtered `truncSteps`), with `selectTruncModexp_deviation`
  transporting the faithful `Δ_N(g^{e₀} mod N, output≪t) ≤ A·Δ_N(L) + A·2^t` bound ONTO the coherent
  gate (`Δ_N(L)` explicit/carried), plus unitary/resource, packaged
  `cfs_coherentTruncSelect_modexp_weld`.  The MASKED-STATE bridge (fixed decoded `e₀`):
  `selectTruncModexp_seed_readout` (seed `s` ↦ output `s + f̃`), `selectTruncModexp_masked_support`
  (seed-window output support = window `[f̃, f̃+W)`), `selectTruncModexp_support_eq_maskedApprox`
  (that support IS the `winFin` support of `maskedApprox`), `selectTruncModexp_masked_uc_eval`
  (`uc_eval` maps the uniform seed superposition to the shifted output window).  Qiskit-cross-checked
  on a certified concrete instance (`scripts/emitters/EmitCoherentTruncSelectQASM.lean`).
- **Target-register Born MARGINAL — VERIFIED at BOTH fixed-`e₀` AND all-`e`.**  `CoherentMaskedMeasure`
  builds a genuine measurement probability `targetMarginalProb` over the interleaved `gidney_target_val`
  register and proves `selectTruncModexp_maskedApprox_target_marginal` (fixed `e₀`: measuring yields
  `‖maskedApprox(v)‖²`).  `CoherentAllE` extends it to the ALL-`e` superposed output on the
  PAPER-FAITHFUL branch-dependent gate `selectTruncModexpOf P ainvssOf …` (branch `e` uses table
  `ainvssOf e`): `selectTruncModexpOf_allE_masked_target_marginal` (mixture
  `∑_e ‖amp e‖²·‖maskedApprox_{f̃(e)}(v)‖²`), `_allE_uniform_…` (average), `_allE_target_marginal_total`
  (a normalized PROBABILITY distribution under `∑‖amp‖²=1`, `0<W`, AND the per-`e` window-fit
  `f̃(e)+W ≤ 2^(accBits+1)`).

## NOT VERIFIED (open; do not claim)

- **Coherent masked PURE STATE — VERIFIED (`CoherentMaskedQPE.lean`).**  The full post-oracle pure
  state on the ACTUAL welded gate is now proved: `selectTruncModexpOf_allE_state_sum` shows
  `uc_eval (toUCom (selectTruncModexpOf …))` of the exponent+mask superposition equals the explicit
  `∑_{e,s}` of output basis states with all amplitudes intact (NOT a marginal), and
  `selectTruncModexpOf_allE_state_normalized` confirms it is a genuinely NORMALIZED unit vector under
  `0<W ∧ ∑_e‖amp e‖²=1` (Parseval on the distinct `(e,s)` output indices).
- **Syntactic masked period-finding circuit — VERIFIED as a circuit + state at the IQFT stage.**
  `maskedPeriodFindingCircuitOf` = the SAME welded oracle `toUCom (selectTruncModexpOf …)` then an
  inverse-QFT `SQIRPort.IQFT m` shifted onto the EXPONENT register `[gidney25Dim, gidney25Dim+m)` via
  `map_qubits`; `maskedPeriodFindingCircuitOf_state_eq` gives the exact state at the inverse-QFT stage
  (= IQFT applied to the post-oracle sum).
- **Explicit post-IQFT expansion — VERIFIED (`MidRegisterIQFT.lean` + `CoherentMaskedQPE.lean`).**  The
  middle-register `IQFT` is now expanded to an explicit finite sum.  The reusable middle-register kron
  bridge `uc_eval_IQFT_kron_mid` (`= uc_eval_map_qubits_shift_kron_vec ∘ uc_eval_control_register_circuit_
  kron_vec ∘ iqft_correct`, i.e. skip data, act on the middle, identity on scratch — exactly the
  `bit_reversal_adapter_kron_mid` composition) + `uc_eval_IQFT_expWindow_sum` give **Theorem C.1**
  `maskedPeriodFindingCircuitOf_postIQFT_state_sum`: `uc_eval (maskedPeriodFindingCircuitOf …) * input =
  ∑_{e,s,y} (amp e·1/√W·IQFT_matrix m y v_{e,s})·|output, exponent window ↦ y⟩`.  ENDIANNESS is HONEST:
  `v_{e,s}` is the literal register value (`= bitReverseVal m e`, since `decodeExp` is little-endian while
  `f_to_vec` is MSB-first), NOT idealized to `e`.
- **Exponent-register measurement probability — VERIFIED (phase-preserving).**  `expMarginalProb` measures
  the MIDDLE exponent register IN PLACE (`natExpVal`, NOT target marginalization).  **Theorem C.2**
  `maskedPeriodFindingCircuitOf_exp_marginal` = the Born fibre sum `∑_i [natExpVal(i)=y0]·‖∑_{(e,s,y):idx=i}
  amp e·1/√W·IQFT_matrix m y v_{e,s}‖²` — each fibre amplitude a COHERENT sum, so interference between
  exponent branches sharing a post-oracle environment is retained (reusable engine `expMarginalProb_basis_
  sum`).  Adversarial audit (3 skeptics): SOUND, phase-preserving, non-vacuous, same circuit.
- **Endianness OPERATIONALIZED + measurement is a genuine DISTRIBUTION — VERIFIED
  (`CoherentMaskedQPESuccess.lean`).**  `postOracle_window_eq_bitReverse`: the exponent register NUMERIC
  value the inverse-QFT reads `= bitReverseVal m e` (little-endian arithmetic seed vs MSB-first `f_to_vec`,
  proven — not handwaved); `natExpVal_overwriteWindow_eq_bitReverse`: the measured outcome `= bitReverseVal m
  y`.  `expMarginalProb_total_eq_normSq` (exponent distribution sums to `∑‖ψ‖²`) + `sum_normSq_uc_eval_
  preserved` (norm preservation via genuine unitarity `uc_eval_unitary_of_wellTyped`) ⇒
  `maskedPeriodFindingCircuitOf_exp_marginal_total = 1` (C.2 IS a genuine probability distribution under
  `0<W ∧ ∑‖amp‖²=1`).  `pfcBranchCoeff_qpe_form`: the branch coefficient `= amp e·1/√W·IQFT_matrix m y
  (bitReverseVal m e)` (the `qpe_amp`-convention shape, bit-reversal exposed).
- **★ FINDING — the existing AP peak-law route is BLOCKED for the circuit as-built by a bit-reversal
  (adversarial audit CONFIRMED).**  The LEAN-PROVED fact (`postOracle_window_eq_bitReverse`) is that the
  value the inverse-QFT transforms is `bitReverseVal m e` (little-endian oracle `decodeExp` vs MSB-first
  IQFT).  CONSEQUENCE (a correct INFERENCE from that proved fact, NOT itself a formalized theorem, no
  counterexample formalized): a period-`r` orbit `{e₀+j·r}` is transformed as the BIT-REVERSED set
  `{bitReverseVal m (e₀+j·r)}`, which generically is not an arithmetic progression, so the AP peak-law route
  (`qpe_prob_peak_bound`) does not apply — `maskedPeriodFindingCircuitOf` as-built does not period-find via
  that route.  We do NOT claim success for the un-reversed circuit.  The FIX is an explicit
  `SQIRPort.bit_reversal_swaps m` on the exponent register before the
  inverse-QFT (the existing `QFT.BitReverseAdapter`, which maps `|bitReverseVal m e⟩ ↦ |e⟩`): the register
  value becomes `e`, the amplitude becomes `∑ IQFT_matrix m y e` over the AP, and `qpe_prob_peak_bound`
  (`|2^m·θ−y|≤1/2 ⇒ qpe_prob ≥ 4/π²`) applies.
- **★ CORRECTED CIRCUIT — the fix is BUILT and VERIFIED (`CoherentMaskedQPEFixed.lean`).**
  `maskedPeriodFindingCircuitOfBR := (toUCom selectTruncModexpOf) ; expBitReverse ; IQFT` inserts
  `expBitReverse = map_qubits (·+gidney25Dim) (SQIRPort.bit_reversal_swaps m)` between oracle and inverse-QFT
  (oracle stage EXACTLY the tcount-counted object).  `_wellTyped` (whole 3-part `BaseUCom`), `_cnotCount`/
  `_oneQCount` (BaseUCom accounting; oracle summand symbolic, bit-reversal `3⌊m/2⌋`+`1` CLOSED via
  `bit_reversal_swaps_bridge` + `cnotCountU_bit_reversal_swaps`, IQFT concrete).
  ★★ `postBR_state`: `uc_eval(expBitReverse) · f_to_vec dim (out e s) = f_to_vec dim (overwriteWindow …
  (out e s) e)` — the post-oracle window value `bitReverseVal m e` is converted to `e` (via
  `bit_reversal_adapter_kron_mid` + involutivity); with `overwriteWindow_window_value` (window value `= e`),
  this PROVES the exponent register entering the inverse-QFT holds exactly `e` (the true period orbit), not
  its bit-reversal.  Reusable `uc_eval_bitReverse_expWindow` (bit-reversal on a window, analogue of
  `uc_eval_IQFT_expWindow_sum`).
- **★ CORRECTED post-IQFT state + output observable — VERIFIED.**  `maskedPeriodFindingCircuitOfBR_postIQFT_
  state_sum`: `uc_eval(maskedPeriodFindingCircuitOfBR …)·input = ∑_{e,s,y} amp e·(1/√W)·IQFT_matrix m y
  ⟨e%2^m,_⟩ · |out, exp-window↦y⟩` — the CLEAN `qpe_amp` coefficient with the register value `e` (NOT
  `bitReverseVal m e`), on the actual corrected circuit (`pfcBRBranchCoeff_qpe_form`: `⟨e%2^m⟩=⟨e,he⟩`).
  OUTPUT ENDIANNESS resolved: `rawExpVal` (MSB-first raw decoder, matching `basis_vector`/`s_closest`/
  `prob_partial_meas`) with `rawExpVal_overwriteWindow_eq`: the corrected output read RAW `= y` (the Fourier
  index), while little-endian `natExpVal` reads `bitReverseVal m y` — so the raw/`s_closest` observable
  reports the peak index directly.
- **★ CORRECTED RAW BORN MARGINAL — VERIFIED.**  `maskedPeriodFindingCircuitOfBR_rawExp_marginal`: the RAW
  (MSB-first) exponent measurement probability of `uc_eval(maskedPeriodFindingCircuitOfBR …)·input` is the
  phase-preserving fibre sum `∑_i [rawExpVal(i)=y0]·‖∑_{(e,s,y):idx=i} pfcBRBranchCoeff‖²` — CONSUMES the
  state-sum (not re-derived) via the reindex + the reusable engine.  The marginal machinery is now
  FACTORED: `decoderMarginalProb_basis_sum` (generic decoder `dec:Nat→Nat`) with `expMarginalProb_basis_sum`
  and `rawExpMarginalProb_basis_sum` as THIN corollaries (no duplicated basis-sum proof).
  `pfcBRBranchIdx_rawExpVal`: branch `(e,s,y)` reads raw outcome `y`; `..._rawExp_marginal_fibre`: the
  outcome-`y0` fibre only receives branches with `y=y0` (the bridge before `qpe_prob_peak_bound`).
- **★★ WELDED TWO-REGISTER MASKED EH CIRCUIT (cont. 30, `SelectTruncEHModexp.lean`).**  A TRUE welded
  two-register masked/truncated EH modexp gate `selectTruncEHModexpOf`, on ONE syntactic `Gate`, with
  ALL same-object theorems kernel-clean.  KEY DESIGN: the two coherent input registers are the low
  `nx=ℓ+m` bits (`x`) and high `ny=ℓ` bits (`y`) of a single concatenated `(nx+ny)`-bit exponent
  register; Gidney's DIRECT convention `h=g^(N-1)` gives the COMBINED exponent `E = x+d·y` (`d=N-1`),
  so ONE `selectGate` (m := nx+ny) with body `selectTruncModexpBodyOf … (combinedExp nx d e)` reuses
  the ENTIRE single-register value chain verbatim (`combinedExp nx d e := e%2^nx + d·(e/2^nx)`;
  `combinedExp_encode`: on `e=x+2^nx·y` with `x<2^nx`, `= x+d·y`).  Theorems: `_wellTyped`, `_uc_eval`
  (basis semantics via `uc_eval_toUCom_acts_on_basis`), `_tcount` (exact, exponential), `_target_eq`
  (collapse to branch `combinedExp nx d e₀` via `selectGate_applyNat_eq_branch`), `_readout_seeded`,
  ★`_seed_readout` (on the `(x,y)`-seed input: output register reads `s + truncCleanReadout … (x+d·y)`
  — the genuine combined-exponent masked readout), ★`_seed_deviation` (`modDev N (ehCfsTarget g h N x y)
  (readout·2^t) ≤ A·Δ_N(∏P)+A·2^t` via the single-register capstone
  `gidney25TruncModexp_gexpN_deviation_of_modulus_dev` at exponent `E` + `ehCfsTarget_eq_gpow_direct`
  identifying `g^E mod N = ehCfsTarget`), `_exp_preserved` (concatenated `(x,y)` register survives —
  sets up the two-register IQFT).  HONEST: `2^(nx+ny)`-branch brute-force SELECT (exponential; per-branch
  precomputed `ainvssOf` tables), same caveat as single-register; readout is the combined single-base
  modexp (genuine residue-fold output), approximating `ehCfsTarget`.  Assumption 1 (`Δ_N(∏P)`) carried.
  SIGN BRIDGE (cont. 31, `EHPlusConvention.lean`): the welded gate's Gidney-direct target `x+d·y`
  disagrees in SIGN with the EH stack's `x−d·y` (`EkeraHastadCircuit.ehTarget`, `EkeraLemma7.ehBe`).
  `ekera_lemma7_unconditional_plus` proves the SAME `≥2^{-(ℓ+m+2)}` good-pair bound for the PLUS
  convention DIRECTLY — outcome range `ehEPlus := Ico 0 (2^(ℓ+m)+2^ℓ·d)` (shifted/asymmetric), fibre
  `ehBePlus` (`x+b·d=e`) — by instantiating parametric `ekera_lemma7` with plus `E`/`Be` + the same
  `good_pair_angle_le` (counting bounds `≤2·2^(ℓ+m)`, `∑=2^(2ℓ+m)` are sign-symmetric).  So the direct
  target has the good-pair bound WITHOUT asserting the minus theorem applies (⚠ EXPRESSION-level: the
  plus SUM over ehEPlus/ehBePlus, NOT yet a circuit Born prob).  MARGINAL BUILDING BLOCKS (cont. 32):
  `combinedExp_lt` + `selectTruncEHModexpOf_seed_deviation_global` (global `x+d·y<2^M` from EH widths,
  drops per-branch `hE`); `SelectTruncEHModexpSplit` (split decoders `decodeExp_split`/`_low_eq_mod`
  `=%2^nx`/`_high_eq_div` `=/2^nx` + per-subregister preservation `_x_preserved`/`_y_preserved`);
  `EHTwoRegIQFT` (`uc_eval_twoRegQFT_kron_mid`/`_mid_split` — the product `IQFT_matrix nx ⊗ IQFT_matrix
  ny` action on the middle window, reusing `TwoRegisterQFT.twoRegQFT`).  WELDED CIRCUIT BUILT (cont. 33,
  `EHPeriodFinding.lean`): `ehPeriodFindingCircuitBR := (toUCom selectTruncEHModexpOf) ; bitReverse_x ;
  bitReverse_y ; twoRegQFT-mid` (a real `BaseUCom`); `ehPeriodFindingCircuitBR_wellTyped` (whole circuit
  well-typed); per-subregister ENDIANNESS OBSERVATIONS `ehPostOracle_xWindow_eq_bitReverse` /
  `_yWindow_eq_bitReverse` (post-ORACLE, PRE-bit-reversal: x/y windows read `bitReverseVal nx x` /
  `bitReverseVal ny y`).  TWO-BLOCK BIT-REVERSAL ACTION DONE (cont. 34): `ehBitReverse_two_block_action`
  (a REUSABLE tensor lemma: X-then-Y reversal on `left ⊗ |bitReverseVal nx x⟩ ⊗ |bitReverseVal ny y⟩ ⊗
  data` recovers `left ⊗ |x⟩ ⊗ |y⟩ ⊗ data`, reusing `bit_reversal_adapter_two_block_contig` shifted over
  the prefix).  POST-ORACLE SPLIT + POST-BIT-REVERSAL BASIS DONE (cont. 35): `ehPostOracle_split`
  (`f_to_vec` of the concrete oracle output = split-tensor `left ⊗ |bitReverseVal nx x⟩ ⊗ |bitReverseVal
  ny y⟩ ⊗ data`, via `fToVec_split4` + the two endianness observations) → `ehPostBitReverse_state` (apply
  `ehBitReverse_two_block_action`: the two circuit bit-reversal stages rewrite the windows to RAW `|x⟩ ⊗
  |y⟩` — the "IQFT input is raw x,y" theorem).  TWO-REGISTER IQFT EXPANSION DONE (cont. 36,
  `EHTwoRegIQFT.lean`): `kron_two_basis_iqft` (product kernel `IQFT_matrix nx j⟨x⟩·IQFT_matrix ny k⟨y⟩`
  via `IQFT_matrix_mul_basis_sum` + kron bilinearity) + `ehTwoRegIQFT_expand` (`uc_eval(twoRegQFT-mid) *
  (left ⊗ (|x⟩⊗|y⟩) ⊗ data) = ∑_{j,k} (product kernel) • (left ⊗ (|j⟩⊗|k⟩) ⊗ data)`, reuses
  `uc_eval_twoRegQFT_mid_split`).  ASSOC/CAST + DIM BRIDGES DONE (cont. 37): `kron_vec_cast_right`
  (`kron_vec left (QState.cast h w) = QState.cast _ (kron_vec left w)`, via `2^a=2^b⟹a=b` subst) +
  `ehKron_regroup` (right-nested `left⊗(u⊗(v⊗data))` → grouped `QState.cast _ (left⊗((u⊗v)⊗data))`,
  REUSES imported `kron_vec_assoc`) + `ehSelectModexpDim_grouped`/`_split` (omega dim bridges).
  **★★★ POST-IQFT BASIS STATE-SUM ON THE WELDED CIRCUIT — CLOSED (cont. 38, kernel-clean).**
  `ehPeriodFindingCircuitBR_postIQFT_basis_state_sum` (`EHPeriodFinding.lean`): LHS is LITERALLY
  `uc_eval (ehPeriodFindingCircuitBR …) * f_to_vec (selectModexpDim …) (selectTruncSeedInput … (x+2^nx·y) s)`
  — the ACTUAL welded circuit on the real seed basis input, NOT a hand-written post-oracle vector.  RHS =
  the double Fourier superposition `∑_{j:Fin 2^nx} ∑_{k:Fin 2^ny} (IQFT_matrix nx j⟨x⟩ · IQFT_matrix ny
  k⟨y⟩) • (post-oracle data with the two exponent windows overwritten to j,k)`.  Proof COMPOSES EXACTLY:
  `uc_eval_seq` (expose the 4-stage product) + `selectTruncEHModexpOf_uc_eval` (oracle) +
  `ehPostBitReverse_state` (bit-reversals → raw x,y) + `ehKron_regroup` (right-nested→grouped) +
  `ehTwoRegIQFT_expand` (two-register IQFT double sum), threaded across the THREE dimension associations
  (`selectModexpDim` / split-4 / grouped) by NEW reusable `matReindex` cast lemmas `fToVec_matReindex`,
  `ucShift_matReindex` (`map_qubits`' output dim is a free annotation ⇒ same AST at both dims, no `▸`
  transport needed on the circuit), `matReindex_matReindex` (compose two recasts), then distributed with
  `matReindex_sum`/`matReindex_smul`.  All `#verify_clean` (axioms ⊆ {propext, Classical.choice,
  Quot.sound}; no sorry/admit/native_decide).  Targeted module build GREEN (8592 jobs); CFS umbrella
  rebuilt after cache churn (the transient upstream `GateToUCom.lean` WIP that once blocked it has been
  fixed — no longer reproduces).
  **★★★ UNIFORM `(x,y,s)` STATE-SUM + RAW `(j,k)` BORN MARGINAL — CLOSED (cont. 39, kernel-clean).**
  (1) `EHPeriodFinding.ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum`: `uc_eval (welded circuit) *
  (∑_{x:Fin 2^nx}∑_{y:Fin 2^ny}∑_{s<W} amp(x+2^nx·y)·(1/√W) • |seed x y s⟩)` = the `x,y,s`-sum of the
  per-basis two-register Fourier double sums — pure `Matrix.mul_sum`/`Matrix.mul_smul` linearity + the
  basis theorem (the `selectTruncModexpOf_allE_state_sum` template lifted to two registers).  (2) NEW file
  `EHTwoRegBornMarginal.lean` (wired into `Shor/CFS.lean`): the honest measurement layer.
  `ehPeriodFindingCircuitBR_rawTwoReg_marginal` + `_pair`: the Born probability of jointly reading the two
  exponent windows (raw/MSB-first `rawExpVal`) as frequency pair `(j₀,k₀)` on the welded uniform state =
  the PHASE-PRESERVING coherent fibre sum `∑_i [decoder(i)=…]·‖∑_{branch a → i} ehBranchCoeff a‖²`
  (interference retained).  Chain: `ehOverwriteTwo` (two-window overwrite) + `ehKron_expWindows_reassemble`
  (grouped `|oracle⟩⊗(|j⟩⊗|k⟩)⊗|data⟩` = `f_to_vec (ehOverwriteTwo …)`, two-window analogue of
  `kron_expWindow_reassemble`) + `ehMatReindexKron_eq_basis` (matReindex(kron)=basis, reuses
  `fToVec_matReindex`) → `ehPeriodFindingCircuitBR_uniform_branchSum` (state = `∑_{(x,y,s,j,k)}
  ehBranchCoeff • |ehBranchIdx⟩`, `Finset.sum_product` flatten) → reuses GENERIC
  `CoherentMaskedMeasure.decoderMarginalProb_basis_sum` (joint decoder `ehRawPairVal = rawExpVal_x +
  2^nx·rawExpVal_y`) → `_pair` form via `ehRawPairVal_eq_iff` (base-`2^nx` uniqueness) reads the fibre as
  `(rawExpVal_x = j₀ ∧ rawExpVal_y = k₀)`.  Window read-backs `ehOverwriteTwo_x_value`/`_y_value` reuse the
  `nat_to_funbool` inverse.  8 `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}); CFS
  umbrella build GREEN (8615 jobs); scan clean.  NO masked/exact fibre id, NO Assumption-2, NO EkeraSuccess.
  **NORMALIZATION HYGIENE (cont. 40, kernel-clean).**  (a) `ehBranchIdx_rawExpVal_x`/`_y`/`_ehRawPairVal`:
  the branch index reads back its own Fourier outcomes `(j,k)` (decoder sanity, via `ehOverwriteTwo_x/y_value`).
  (b) `ehTwoRegMarginalProb_total_eq_normSq` (GENERIC, any ψ): summing the joint marginal over ALL pairs
  `(j,k)` recovers `∑_i ‖ψ_i‖²` — a COMPLETE measurement (every `i` in exactly one `(rawExpVal_x,rawExpVal_y)`
  fibre; two-register analogue of `expMarginalProb_total_eq_normSq`; `← Finset.sum_product'` +
  `Finset.sum_comm` + `Finset.univ_product_univ` reorder + per-`i` `Finset.sum_eq_single`).  (c)
  `ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_input_normSq`: on the welded circuit, `∑_{j,k}
  marginal = ∑_i ‖input_i‖²` — probability CONSERVATION via GENUINE unitarity
  (`sum_normSq_uc_eval_preserved` + `ehPeriodFindingCircuitBR_wellTyped`, covers the inverse-QFT).  5 more
  `#verify_clean`.
  **★★★ THE RAW `(j,k)` MARGINAL IS A PROBABILITY DISTRIBUTION — CLOSED (cont. 41, kernel-clean).**  NEW
  file `EHTwoRegNormalization.lean` (wired into `Shor/CFS.lean`).  The reviewer's guardrail is honoured: the
  seed `s` lives in the `(accBits+1)`-bit Gidney accumulator, so every `= 1` result carries the EXPLICIT FIT
  `W ≤ 2^(accBits+1)`.  `selectTruncSeedInput_seed_decode` (the seed's Gidney target register decodes to
  `s % 2^(accBits+1)`, via `adder_input_F_target` + `gidney_target_val_eq_sum_when_bits_match`);
  `selectTruncSeedInput_funbool_inj` (basis index `funbool_to_nat …(seed …(x+2^nx·y) s)` INJECTIVE in
  `(x,y,s)` under `s,s' < 2^(accBits+1)`: recover `e=x+2^nx·y` by `decodeExp_congr` on the agreeing funbools
  [`funbool_agree_of_funbool_to_nat_eq` = `funbool_to_nat_testBit`] + `selectTruncSeedInput_decode`, split by
  base-`2^nx`; recover `s` by the seed decoder + `natTargetVal_funbool`);
  `ehPeriodFindingCircuitBR_uniform_input_normSq` (input state squared norm `= ∑_{x,y} ‖amp(x+2^nx·y)‖²` via
  `basis_sum_normSq_weighted` on the distinct seeds + `s`-sum collapse of `1/√W`);
  `ehPeriodFindingCircuitBR_postIQFT_normSq_one` (post-circuit UNIT vector) and
  `ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one` (**∑_{j,k} marginal = 1** — genuine probability
  distribution on the ACTUAL welded circuit) under `0<W`, `W≤2^(accBits+1)`, `∑_{x,y}‖amp(x+2^nx·y)‖²=1`.  6
  `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}).  GOTCHA: the `basis_sum_normSq_weighted`
  application over the 2-D `(x,y,s)` product needs the coeff/idx lambda ARGUMENT TYPES annotated
  (`fun a : Fin(2^nx)×Fin(2^ny)×Nat => …`) — without it the `a.1.val` projections leave metavars → `whnf`
  blowup; `set_option maxHeartbeats 1000000` on the input-norm theorem.  NO masking, NO fibre id, NO
  EkeraSuccess.
  **WELDED GOOD-PAIR EVENT + HYPOTHESIS-GATED PLUS BRIDGE (cont. 42, kernel-clean).**  NEW file
  `EHWeldedGoodPair.lean` (wired into `Shor/CFS.lean`).  `EHGoodPairPlus ℓ m d j k :=
  |Int.bmod (2^m·k − d·j) (2^(ℓ+m))| ≤ 2^(m-2)` (+ Decidable);
  `ehWeldedGoodPairProbPlus` = the ACTUAL welded raw `(j,k)` marginal (`ehTwoRegMarginalProb` of
  `uc_eval (ehPeriodFindingCircuitBR … (ℓ+m) ℓ …) * uniform-input`, EH widths `nx=ℓ+m, ny=ℓ`) SUMMED over
  good pairs — NO abstract `maskedGoodProb`.  BORING FACTS PROVED: `ehTwoRegMarginalProb_nonneg` (sum of
  `normSq` ≥ 0), `ehWeldedGoodPairProbPlus_nonneg`, `ehWeldedGoodPairProbPlus_le_one` (sub-sum of the
  total-mass-1 marginal — `rw [← …_marginal_total_eq_one]` then termwise `Finset.sum_le_sum` + nonneg;
  reuses the `=1` theorem, NO new normalization).  REFACTORED (cont. 42b, reviewer flagged the monolithic
  arbitrary-`amp`/`W` exact-equality as over-strong/wrong-shape): (i) `ehPlusLemma7Expr ℓ m d c` =
  named abbrev for the IDEAL uniform PLUS Lemma-7 RHS (indep of amp/W); `ehPlusLemma7Expr_lower` =
  `ekera_lemma7_unconditional_plus`.  (ii) **★★★ PROVABLE branch expansion `ehWeldedGoodPairProbPlus_branch_fibre_sum`:
  the ACTUAL welded event prob = ∑_{good (j,k)} of the phase-preserving coherent fibre expression from
  `ehPeriodFindingCircuitBR_rawTwoReg_marginal_pair` (unfold + `Finset.sum_congr`×2 + rw marginal_pair;
  makes NO reference to EH — pure welded-marginal unfolding, the honest start of the masking analysis).**
  (iii) `ehUniformAmp ℓ m := (√(2^(2ℓ+m)))⁻¹` + `ehUniformAmp_normalized` (∑_{x,y}‖·‖²=1).  (iv) TWO honest
  premises: `WeldedPlusFibreExpr` (exact equality — kept WITH warning it's wrong-shape for masked/general
  amp) and the RIGHT-SHAPE `WeldedPlusFibreLower … pDeviant := (1−pDeviant)·ehPlusLemma7Expr ≤
  ehWeldedGoodPairProbPlus … (ehUniformAmp ℓ m) W` (masking degradation LOWER bound, uniform amp).
  `ehWeldedGoodPairProbPlus_ge_of_stability` (`pDeviant≤1`): `(1−pDeviant)·2^{-(ℓ+m+2)} ≤
  ehWeldedGoodPairProbPlus … uniformAmp` via `le_trans (mul_le_mul_of_nonneg_left ehPlusLemma7Expr_lower
  (1−pDev≥0)) hstab`.
  **OPERATIONAL CONTRACT + EKERÅ CONNECTION (cont. 43, kernel-clean).**  HYGIENE: dropped the unused
  `hpD0` from `ge_of_stability` (warning-free now).  `structure WeldedGidneyAssumption2Plus … (pDeviant)`
  = the NAMED, non-vacuous masking contract bundling `pDev_nonneg`/`pDev_le_one`/`degradation`
  ((1−pDeviant)·`ehPlusLemma7Expr` ≤ `ehWeldedGoodPairProbPlus … uniformAmp`); docstring = Gidney's
  empirical Assumption 2 (measurement stability under masking, grounded in
  `selectTruncEHModexpOf_seed_deviation_global`/`EHMaskedDeviation` VALUE-deviation → probability factor —
  NOT a Lean algebra lemma).  `WeldedGidneyAssumption2Plus.to_WeldedPlusFibreLower` (= `.degradation`) +
  `ehWeldedGoodPairProbPlus_ge_under_assumption2` (welded good-pair `≥ (1−pDeviant)·2^{-(ℓ+m+2)}` from the
  contract).  EKERÅ CONNECTION: `ehWeldedEkeraShortDLPSuccess_ge (hA2 : WeldedGidneyAssumption2Plus)
  (S : EkeraDLPSuccess)` returns the CONJUNCTION (welded good-pair bound) ∧ (`S.success_ge`:
  `ekeraGoodFactor τ·ekeraBalancedFactor Δ t τ ≤ S.successProb`) — reuses `EkeraSuccess.EkeraDLPSuccess`
  (imported, no cycle; namespace FormalRV.CFS) VERBATIM via the SAME carried-witness pattern as
  `Capstone` (S = abstract measurement-distribution seam).  ⚠ REMAINING GAP (documented, NOT asserted):
  the LINK `S.condGood`/`good_obl` ↔ welded good-pair mechanism (marginal decomposition per first-register
  `j` + `ekeraGoodFactor τ` matched to the welded floor `2^{-(ℓ+m+2)}`).  11 `#verify_clean` (standard
  axioms).
  **WELDED→EKERÅ MARGINAL DECOMPOSITION (cont. 44, kernel-clean).**  NEW file
  `EHWeldedEkeraDecomposition.lean` (wired) — REPLACES the arbitrary carried `S` with an `EkeraDLPSuccess`
  CONSTRUCTED from the welded marginal.  Header of `EHWeldedGoodPair.lean` de-staled (was "NO Assumption-2,
  NO EkeraSuccess"; now: Assumption-2 = the explicit `WeldedGidneyAssumption2Plus`, Ekerå carried through
  `S`, decomposition link open).  `ehWeldedUniformState` (factored state); `ehWeldedFirstRegMarginalPlus j
  := ∑_k marginal(j,k)` (`measProb`); `ehWeldedGoodMassPlus j := ∑_{k:good} marginal(j,k)`;
  `ehWeldedCondGoodPlus j` = DIVISION-SAFE `if measProb=0 then 0 else goodMass/measProb`.  PROVED:
  `_nonneg`, `_goodMass_le_measProb` (good⊆all+nonneg), `ehWeldedGoodPairProbPlus_eq_sum_goodMass`
  (decomposition, `rfl`), `ehWeldedFirstRegMarginalPlus_total` (∑_j measProb=1, `unfold …UniformState; exact
  marginal_total_eq_one`), `ehWeldedMeasProb_mul_condGood` (`measProb·condGood=goodMass`: `split_ifs`;
  measProb=0 ⇒ goodMass≤0∧≥0⇒0; else `mul_comm; div_mul_cancel₀`).  `ehWeldedEkeraInstance` = the
  `EkeraDLPSuccess` with `measProb`/`condGood` = the WELDED quantities, `balancedJ` carried, leaving ONLY
  the two distributional obligations as named hyps: `hgood_obl` (welded Lemma-1: ekeraGoodFactor τ ≤
  condGood j on balancedJ) + `hbalanced_obl` (welded Lemma-2: ekeraBalancedFactor ≤ ∑_{balancedJ}
  measProb).  `ehWeldedEkeraInstance_successProb_eq` (successProb = ∑_{balancedJ} goodMass, via
  measProb·condGood identity).  ★★★ `ehWeldedEkeraSuccess_ge_of_decomposition`: `ekeraGoodFactor τ ·
  ekeraBalancedFactor Δ tE τ ≤ ∑_{balancedJ} ehWeldedGoodMassPlus` — the Ekerå two-factor bound on the
  ACTUAL welded good mass (= the constructed instance's successProb), via `EkeraDLPSuccess.success_ge`.  NO
  arbitrary S.  7 `#verify_clean` (standard axioms); `lake build FormalRV.Shor.CFS` 8618 GREEN.
  **UNIFORM SPECIALIZATION + SMALLNESS BRIDGE + GUARD FIX (cont. 45).**  (P2 guard) `ehWeldedEkeraInstance`
  now takes `hbal_pos` (∀ j∈balancedJ, measProb j ≠ 0) + `hgood_ratio` (`ekeraGoodFactor τ ≤
  goodMass/measProb`, only meaningful at positive measure); `good_obl` DERIVED via `if_neg (hbal_pos j hj)`
  — no over-strong `ekeraGoodFactor ≤ 0` at zero measure.  (Task 1) `ehWeldedEkeraSuccess_ge_uniform_of_decomposition`
  (`amp := ehUniformAmp ℓ m`, `0<W`, `W≤2^(accBits+1)`): CONJUNCTION (Ekerå two-factor bound on welded good
  mass) ∧ (∑_j measProb = 1, via `ehWeldedFirstRegMarginalPlus_total` + `ehUniformAmp_normalized` — forces
  the prob hyps to be USED).  (Task 3) `ehWeldedCircuit_combined_bounds`: DISTINCT conjuncts on the uniform
  welded circuit — (1) total good-pair mass `≥ (1−pDeviant)·2^{-(ℓ+m+2)}` (Assumption-2), (2)
  `ehWeldedGoodPairProbPlus = ∑_j goodMass` (decomposition), (3) balanced-good mass `≥` Ekerå two-factor;
  no implication (1)⇒(3) claimed.  (Task 4, pDeviant smallness, `EHWeldedGoodPair.lean` §10)
  `WeldedDeviantSmallness pDeviant ε := 0≤ε ∧ pDeviant ≤ 2√ε` = the EMPIRICAL probability-degradation step
  ONLY (value-deviation ε proven elsewhere via `selectTruncEHModexpOf_seed_deviation_global`/
  `ehTruncReadout_deviation_of_dev_bound`, NOT hidden inside); `.le_amgm` (`pDeviant ≤ S+ε/S` via
  `SuccessMinimization.cfs_deviant_bound`); ★`ehWeldedGoodPairProbPlus_ge_of_smallness`:
  `(1−2√ε)·2^{-(ℓ+m+2)} ≤ ehWeldedGoodPairProbPlus … uniformAmp` — NON-TRIVIAL floor when `2√ε<1` (no
  pDeviant=1 collapse), via `ge_under_assumption2` + `mul_le_mul_of_nonneg_right (linarith) (positivity)`.
  16 `#verify_clean` total across the 2 files (standard axioms); `lake build FormalRV.Shor.CFS` 8618 GREEN,
  warning-free.
  **SCOREBOARD + SMALLNESS DISCHARGE + LEGACY MARK (cont. 46).**  (i) `ehWeldedEkeraShortDLPSuccess_ge`
  marked ⚠ LEGACY/SUPERSEDED (carries arbitrary `S`); future headlines use the WELDED instance.  (ii) REAL
  smallness discharge (`EHWeldedGoodPair` §10, correct direction, NOT cfs_deviant_bound backwards):
  `WeldedDeviantUpperBound pDeviant ε := ∀ S>0, pDeviant ≤ S+ε/S` (the actual masking bound, `ε` = proven
  value-deviation); `WeldedDeviantUpperBound.to_smallness (0<ε) : WeldedDeviantSmallness pDeviant ε` =
  INSTANTIATE optimizer `S=√ε` + `SuccessMinimization.cfs_deviant_min` (`√ε+ε/√ε=2√ε`) ⇒ `pDeviant≤2√ε`
  (`⟨le_of_lt hε, le_of_le_of_eq (h √ε (sqrt_pos …)) (cfs_deviant_min ε hε)⟩`).  (iii) NAMED welded Ekerå
  obligation structures (`EHWeldedEkeraDecomposition` §7): `WeldedLemma1Plus` {bal_pos, good_ratio} +
  `WeldedLemma2Plus` {balanced} — fields = exactly the `hbal_pos`/`hgood_ratio`/`hbalanced_obl` LHSs, the
  remaining Ekerå Lemma-1/Lemma-2 quantum content.  (iv) ★★★ CANONICAL SCOREBOARD
  `ehWeldedCircuit_final_carried_bounds` (all carried assumptions named: `WeldedGidneyAssumption2Plus` +
  `WeldedDeviantSmallness` + `WeldedLemma1Plus` + `WeldedLemma2Plus`, `0<W`, `W≤2^(accBits+1)`) — 4 DISTINCT
  conjuncts on the ACTUAL uniform welded circuit: (1) `∑_j measProb=1`; (2) `ehWeldedGoodPairProbPlus=∑_j
  goodMass`; (3) total good-pair mass `≥ (1−2√ε)·2^{-(ℓ+m+2)}`; (4) balanced good mass `≥ ekeraGoodFactor
  τ·ekeraBalancedFactor Δ tE τ`.  20 `#verify_clean` across 2 files (standard axioms); `lake build
  FormalRV.Shor.CFS` 8618 GREEN, warning-free.
  **FIRST REAL LEMMA-1 PROGRESS — SHORT-DLP PEAK-LAW BRIDGE (cont. 47).**  De-staled the legacy doc (says the
  marginal-decomposition link is now built, superseded because it carries arbitrary `S`).  NEW file
  `EHWeldedShortDLPBridge.lean` (wired, `open FormalRV.Framework` for `qpe_phase_discrepancy`, import
  `ShortDLPPeakLaw`): `ShortDLPPeakLaw.short_dlp_prob_bound_of_phase_bounds` PROVES the ideal two-register
  product dist `short_dlp_measurement_dist ≥ 2^{-(nx+ny+2)}` from two per-register phase-discrepancy bounds
  (two 1-reg Dirichlet peaks).  `ehWeldedPairMarginal_ge_of_phase_bridge`: under the EXPLICIT identification
  `hbridge` (welded per-`(j,k)` marginal `ehTwoRegMarginalProb … = short_dlp_measurement_dist`, the
  masked→ideal residue-to-phase content) + phase bounds ⇒ welded marginal `≥ 2^{-(nx+ny+2)}` (`rw [hbridge];
  exact short_dlp_prob_bound_of_phase_bounds`).  Supports: `ehWeldedFirstRegMarginalPlus_le_one` (measProb
  j≤1 via `Finset.single_le_sum` + total-mass-1), `ehWeldedGoodMassPlus_ge_single` (goodMass ≥ the single
  good-`k₀` marginal; `Finset.single_le_sum (f:=…) …; simp only [] at h; rwa [if_pos hk₀] at h`).  ★ FIRST
  REAL `WeldedLemma1Plus.good_ratio` instance `ehWeldedGoodRatio_ge_peak_of_bridge`: under the phase bridge
  for a good `(j,k₀)` (`measProb j≠0`), `2^{-(nx+ny+2)} ≤ goodMass j / measProb j` (good `k₀` numerator +
  `measProb≤1` denominator; `rw [le_div_iff₀ hmeas_pos]` + calc).  ⚠ DOCUMENTED FLOOR MISMATCH: this is the
  peak-PROBABILITY floor `2^{-(nx+ny+2)}`, WEAKER than the Ekerå good-FRACTION `ekeraGoodFactor τ` that
  `good_ratio` demands (ekeraGoodFactor is a trigamma FRACTION, generally larger than the exponentially-small
  peak) — matching it needs the good-pair-fraction analysis, NOT the peak height.  4 `#verify_clean`
  (standard axioms); `lake build FormalRV.Shor.CFS` 8619 GREEN.  STILL OPEN (next): (a) DISCHARGE the phase
  bridge `hbridge` (welded coherent fibre = ideal product dist, masked→ideal + residue-to-phase) + the
  `WeldedGidneyAssumption2Plus.degradation` + `WeldedDeviantUpperBound` (from value-deviation); (b) MATCH
  `ekeraGoodFactor τ` (good fraction, not peak) for the real `good_ratio`; `WeldedLemma2Plus` balanced-lattice
  →
  `EHGoodPairPlus := |cresid (2^m·k − d·j) (2^(ℓ+m))| ≤ 2^(m-2)` + per-good-pair bound from
  `ekera_lemma7_unconditional_plus` → anti-cheating masking (measurement-stability from
  `_seed_deviation_global` OR narrow Assumption-2 on the ACTUAL welded Born marginal) → `EkeraSuccess`
  (Assumptions 1&2 explicit).  Also fixed cont. 30:
  `GidneyAssumption2MaskedPeriodFinding` now carries full probability bounds (`0≤pDeviant≤1`,
  `0≤maskedGoodProb≤1`); `ehMasked_contract_inhabited` → `ehMasked_contract_consistent` (logical
  consistency witness ONLY, dummy fields, NOT operational non-vacuity — no welded Born prob yet).
  **ADDITIVE DEVIANT/NONDEVIANT MASS SPLIT + NARROWED `degradation` (cont. 48, kernel-clean).**  A 5-agent
  Explore workflow VERDICT: the full discharge of `WeldedGidneyAssumption2Plus.degradation` is BLOCKED by two
  structural obstructions absent from the repo — (A1) the EH-Lemma-1/2 Gauss-sum/canonical-phase identity that
  would turn the welded coherent branch sum `∑ ehBranchCoeff` (PRODUCT of two IQFT kernels in the INPUT
  `(x,y)` against the OUTCOMES `(j,k)`) into the ideal single-variable centered phase, and (A2) the
  PROVABLY-nonzero masking/truncation deviation.  Achievable honest deliverable = the additive split (pure
  algebra) + a strict narrowing.  NEW file `EHWeldedDeviantSplit.lean` (wired):  ★ `normSq_coherentSum_dev_split`
  (generic): `normSq(∑_S f) = normSq(∑_{¬dev} f) + normSq(∑_{dev} f) + 2·Re((∑_{¬dev})·conj(∑_{dev}))` via
  `Finset.sum_filter_add_sum_filter_not` + `Complex.normSq_add` (cross term carried EXPLICITLY, NOT dropped).
  Three concrete `Finset.filter`-defined sub-masses `ehWeldedNondeviantGoodMass` / `ehWeldedDeviantGoodMass` /
  `ehWeldedCrossGoodMass` (same nested `∑j∑k if good ∑i if fibre …` shape as `..._branch_fibre_sum`,
  restricted to `¬dev` / `dev` / the interference term).  ★★★ `ehWeldedGoodPairProbPlus_deviant_split`
  (generic `dev`): `ehWeldedGoodPairProbPlus = ehWeldedNondeviantGoodMass + ehWeldedDeviantGoodMass +
  ehWeldedCrossGoodMass` EXACTLY (`rw [branch_fibre_sum]` + `Finset.sum_add_distrib` merge + per-fibre
  `normSq_coherentSum_dev_split` + `Finset.filter_filter`; pure algebra, no EH phase, no masking).
  `EHDeviantBranch` (noncomputable, `Classical.propDecidable`): `0 < modDev N (ehCfsTarget g (g^d%N) N x y)
  (gidney_target_val (accBits+1) (applyNat (selectTruncEHModexpOf …) (selectTruncSeedInput … (x+2^(ℓ+m)·y) s))
  · 2^t)` — references ONLY the INPUT `(x,y,s)` + oracle readout, NOT the measured `(j,k)`; NON-CIRCULAR (cf.
  `EKERA_OBLIGATIONS_NARROWING.md`); exactly the quantity bounded by `selectTruncEHModexpOf_seed_deviation`
  (at s=0).  ★★ `weldedGidneyAssumption2Plus_degradation_of_split` (generic) + ★★★
  `weldedGidneyAssumption2Plus_of_deviant_split` (instantiates `dev := EHDeviantBranch`): the LITERAL
  degradation inequality `(1−pDeviant)·ehPlusLemma7Expr ℓ m d c ≤ ehWeldedGoodPairProbPlus … (ehUniformAmp ℓ m)
  W` follows from EXACTLY TWO explicit concrete premises — `hnondev : (1−pDeviant)·ehPlusLemma7Expr ≤
  ehWeldedNondeviantGoodMass` and `hres : 0 ≤ ehWeldedDeviantGoodMass + ehWeldedCrossGoodMass` — via the split
  + `linarith`; packages the full `WeldedGidneyAssumption2Plus` structure.  ⚠ HONEST FRAMING: NOT a discharge —
  the split is a PROVEN exact identity, and the reduction is to a SUFFICIENT pair of premises (hnondev∧hres ⟹
  degradation, strictly stronger).  REMAINING CARRIED content now LOCALIZED & CONCRETE: (i) `hnondev` — the
  nondeviant sub-mass hits the `(1−pDeviant)` ideal floor (WHERE the open A1 Gauss-sum + A2 masking-value→prob
  content lives, now on the NONDEVIANT sub-mass ALONE); (ii) `hres` — deviant+cross residue nonneg (devMass ≥ 0
  always; the cross-term SIGN is the honest residue).  Did NOT claim the clean-fibre identity (blocked), did NOT
  touch Lemma 2 / resource, did NOT instantiate outcome-dependent phases, did NOT claim `good_ratio` from the
  peak floor.  4 `#verify_clean` (standard axioms); `lake build FormalRV.Shor.CFS` 8620 GREEN.
  **MASK-SHIFT FIX (reviewer P1, cont. 49, kernel-clean).**  Reviewer flagged that the cont.48 `EHDeviantBranch`
  was SEMANTICALLY WRONG for masked seeds: it measured `modDev N target (gidney_target_val(readout on seed
  a.2.2.1)·2^t)`, but by `selectTruncEHModexpOf_seed_readout` the readout on seed `s` is `s + truncCleanReadout
  … (x+d·y)` — so for `s>0` it counted the deliberate MASK SHIFT `s` as "deviation" (not the value-deviation
  the proven theorem bounds, which is at `s=0`).  A 4-agent workflow verified the fix + caught a SECOND
  proposed error (a penalty-based single-premise narrowing is UNSOUND: `ehWeldedNondeviantGoodMass` is a
  SUB-component of the welded prob, so `nondev ≤ welded + penalty` is trivial and subtracting the penalty
  RAISES the obligation).  Repairs in `EHWeldedDeviantSplit.lean`:  DELETED (not relabelled) the buggy
  `EHDeviantBranch` + instance + `weldedGidneyAssumption2Plus_of_deviant_split`.  ★ `EHUnmaskedDeviantBranch`
  (seed `0`, mask-free) + `Classical.propDecidable` instance — references only `(x,y)` + mask-free oracle
  output; non-circular AND seed-independent.  ★ `ehBranch_unmasked_readout_eq_truncCleanReadout` (CONSUMES
  `selectTruncEHModexpOf_seed_readout` at `s=0, W=1`: readout = `0 + truncCleanReadout = truncCleanReadout`).
  ★ `ehBranch_masked_readout_sub_seed_eq_truncCleanReadout` (`readout(s) − s = truncCleanReadout` for the
  branch's actual seed under no-wrap — the reviewer's `readoutMinusSeed`, showing WHY the mask must be
  subtracted).  ★ `normSq_perturbation_nonneg` (generic Cauchy–Schwarz: `0 ≤ 2‖n‖‖d‖ + ‖d‖² + 2Re(n·conj d)`
  via `Complex.abs_re_le_norm`+`norm_mul`+`norm_conj`+`nlinarith`).  ★ `ehWeldedCrossPenalty` def +
  `ehWeldedCrossPenalty_add_deviant_cross_nonneg` (SOUND-direction floor `0 ≤ crossPenalty + deviantMass +
  crossMass`, i.e. residue `≥ −crossPenalty` — the quantitative cross handle the reviewer asked for; ⚠ does
  NOT discharge `hres` and is NOT wired into degradation).  ★ `weldedGidneyAssumption2Plus_of_unmasked_split`
  (re-package of the KEPT generic `weldedGidneyAssumption2Plus_degradation_of_split` at `dev :=
  EHUnmaskedDeviantBranch`).  8 `#verify_clean` (standard axioms); `lake env lean` on both
  `EHWeldedDeviantSplit.lean` + `SelectTruncEHModexp.lean` exit 0; `lake build FormalRV.Shor.CFS` 8620 GREEN;
  scan CLEAN.  REMAINING carried (unchanged): `hnondev` (nondeviant floor — A1 Gauss-sum + A2 masking-value→prob),
  `hres` (deviant+cross sign residue, now with the `−crossPenalty` floor made explicit), `0≤pDeviant≤1`, and
  the bridge's fit hyps (`hQfit`/`hP`/`hnw`).
  **★ PAPER-ALIGNMENT NOTE — THE DEVIANT/CROSS SPLIT IS AUXILIARY, NOT THE CANONICAL ROUTE (reviewer, cont.
  50).**  The reviewer (correctly) flagged that the deviant/nondeviant/cross-term Born split, while
  algebraically valid and kernel-clean, is NOT Gidney's masking-proof architecture — and the `hres : 0 ≤
  deviantMass + crossMass` obligation is a PROOF ARTIFACT of the final-marginal decomposition, not a paper
  obligation.  Gidney 2025's masking argument (main.tex ~476–505, 784–815) is a STATE-OVERLAP / INFIDELITY
  argument on the PRE-MEASUREMENT accumulator state (BEFORE the period-finding IQFT/measurement): the actual
  masked state vs the ideal masked state differ by a window-overlap infidelity `≤ ε/S`, and "Assumption 2"
  (an EXPLICIT empirical/modeling assumption, main.tex ~785 — NOT a theorem in the paper) converts that state
  infidelity into a good-outcome probability degradation `(1 − pDeviant)`, `pDeviant ≤ S + ε/S ≤ 2√ε`.  The
  EH good-pair PROBABILITY comes from Ekerå–Håstad Lemma 7 on the IDEAL state (1702.00249 ~453–671): group
  amplitudes by `e = x + b·d`, rewrite the fibre as a one-variable `b`-sum, good-pair phase bound +
  Cauchy–Schwarz.  ⇒ `EHWeldedDeviantSplit.lean` is now marked AUXILIARY/audit (header banner); the canonical
  route = (welded state infidelity ≤ ε/S) + (ideal two-register Born → `ehPlusLemma7Expr` via the `e`-fibre
  rewrite) + (Assumption 2 carried explicitly / `pDeviant ≤ 2√ε` from `WeldedDeviantUpperBound.to_smallness`)
  ⇒ actual welded good-pair `≥ (1 − pDeviant)·2^{-(ℓ+m+2)}`.  Assumption 2 is NOT a fundamental barrier — it
  is carried EXACTLY as the paper's empirical assumption (or a stronger replacement proved), never claimed as
  a theorem the paper proves.  IN PROGRESS toward the state-overlap route.
  **★★ LEG A PROVED — GLOBAL TWO-REGISTER MASKED STATE-OVERLAP INFIDELITY on the welded circuit (cont. 51,
  kernel-clean).**  New file `EHWeldedStateOverlap.lean` (wired) realises the paper's canonical masking route.
  A 6-agent architecture workflow (w7gd922qb) read Gidney main.tex ~476–815 + EH 1702.00249 ~453–671 +
  mapped the Lean fidelity/EH infra, verdict: Leg A (state infidelity) is the genuinely-new CLOSEABLE piece;
  Leg B (ideal Born = Lemma 7) is a large ~2 KLOC Gauss-sum (stays a TRUE premise on the ideal state);
  Assumption 2 is empirical (carried).  Delivered:
  - ★ `ehMaskedIdealGlobal` / `ehMaskedActualGlobal` / `ehGlobalOverlap` — the exponent-indexed ideal (exact
    target) vs actual (deviation-offset) masked pre-measurement states + their overlap `⟨ψ₁|ψ̃₁⟩` (`Fin M →
    Fin D → ℂ`, reusing `MaskedAmplitude.maskedIdeal`/`maskedApprox`).
  - ★ `ehGlobalOverlap_re_eq` (`Re⟨ψ₁|ψ̃₁⟩ = ∑_e (W−d_e)/W`, via `masked_amplitude_identity` per exponent +
    `Complex.re_sum`) + `ehPerE_fidelity_ge` (per-`e` `(W−d_e)/W ≥ 1−ε/S`, `masked_fidelity_ge` cast ℚ→ℝ).
  - ★★★ `ehGlobalMaskedInfidelity_sq_le` — the GLOBAL two-register masked infidelity `1 − (Re⟨ψ₁|ψ̃₁⟩/M)² ≤
    2·(ε/S)`, lifting single-register `masked_infidelity_sq_le` via `global_fidelity_ge` (paper line 501,
    "true for every condition ⇒ bounds the total infidelity") + per-`e` upper bound `(W−d_e)/W ≤ 1`.  This
    is Leg A, PROVED on the state overlap (pre-IQFT; unitary IQFT preserves `⟨⟩`).
  - ★ `ehWeldedGateOffset_le` — GROUNDS Leg A's per-exponent offset `d_e` in the ACTUAL gate: consumes
    `selectTruncEHModexpOf_seed_deviation_global` so `d_e = modDev N (ehCfsTarget) (welded readout·2^t) ≤ N·ε`
    with `ε` = the gate's proven (Assumption-1-carried) deviation `A·Δ_N(∏P)+A·2^t` (A=numP·bits).  (Window
    BASE grounded via `_seed_readout`, consumed in the sibling `ehBranch_unmasked_readout_eq_truncCleanReadout`.)
  - ★ `IdealBornEqLemma7Expr` (Leg B premise: ideal Born good-pair = `ehPlusLemma7Expr`, the deferred `e=x+d·y`
    Gauss-sum — TRUE on the ideal state, unblocking the wrong-shape `WeldedPlusFibreExpr`) + `.floor` (inherits
    `≥ 2^{-(ℓ+m+2)}` via `ekera_lemma7_unconditional_plus`).
  - ★★★ `ehWeldedEHStateOverlapSuccess_ge` — CANONICAL: actual `ehWeldedGoodPairProbPlus ≥ (1−2√ε)·2^{-(ℓ+m+2)}`
    under `WeldedGidneyAssumption2Plus` (empirical) + `WeldedDeviantUpperBound` (paper's `∀S>0, pDeviant≤S+ε/S`
    → `.to_smallness` → `≤2√ε`); conclusion on the ACTUAL welded probability, not an abstract `maskedGoodProb`.
  6 `#verify_clean` (standard axioms); `lake build FormalRV.Shor.CFS` 8621 GREEN; scan CLEAN.  CARRIED
  (named, honest): Leg B `IdealBornEqLemma7Expr` (the ~2 KLOC ideal-Born=Lemma7 Gauss-sum, NOT closed);
  Gidney Assumption 2 (empirical, `WeldedGidneyAssumption2Plus`/`WeldedDeviantUpperBound`); window fit /
  no-wrap hyps.  Did NOT claim full welded success (gated on Leg B premise + empirical Assumption 2), did NOT
  do resource counting.
  **★★ FIX PASS — overclaim fixed + Leg A made GENUINELY WELDED + linear deficit (reviewer P0/P1/P3, cont.
  52, kernel-clean).**  Reviewer flagged 3 issues on cont.51: (P0) `ehWeldedEHStateOverlapSuccess_ge` did NOT
  actually consume Leg A/gate-offset/IdealBorn — it just called `ehWeldedGoodPairProbPlus_ge_of_smallness`
  through the abstract premises (Leg A proven nearby but NOT load-bearing); (P1) `ehMaskedActualGlobal` used a
  forward window `[base+dev,base+dev+W)` but the gate only gives a MODULAR-distance bound, and the squared
  `2ε/S` didn't match Gidney's `S+ε/S`; (P2) `IdealBornEqLemma7Expr` used a free `idealGoodProb:ℝ`.  Fixes in
  `EHWeldedStateOverlap.lean`:
  - P0: RENAMED `ehWeldedEHStateOverlapSuccess_ge` → `ehWeldedEHSuccess_of_A2_smallness` with a ⚠ banner
    ("A2/SMALLNESS WRAPPER — does NOT consume Leg A"); it is an honest thin re-export.
  - P1 (symmetric modular overlap): `winFin_inter_card_dist` (`|[a,a+W)∩[b,b+W)| = W−dist(a,b)`, sign-independent,
    overlap region `[max a b, min a b+W)`) + `masked_amplitude_identity_dist` (`⟨maskedIdeal a|maskedIdeal b⟩
    = (W−dist a b)/W`, arbitrary bases). `ehMaskedGlobal`/`ehGlobalOverlapGen` (general actual bases, not forward
    offset).
  - P1 (LINEAR deficit): ★★★ `ehGlobalLinearDeficit_le` — `1 − Re⟨ψ₁|ψ̃₁⟩/M ≤ ε/S` (Gidney's boxed `ε/S`, NO
    squared factor 2), per-`e` `(W−d_e)/W ≥ 1−ε/S` (`masked_fidelity_ge` at `d:=dist`) summed.
  - P1 (WELDED instantiation): ★★★ `ehWeldedLinearDeficit_le` — the linear deficit with IDEAL bases =
    `ehCfsTarget g h N x_e y_e` and ACTUAL bases = the LITERAL welded readouts `gidney_target_val …
    (Gate.applyNat (selectTruncEHModexpOf …) …) · 2^t`; per-`e` `dist ≤ N·ε` DERIVED by consuming
    `ehWeldedGateOffset_le` (⇒ modDev ≤ N·ε) ∘ no-wrap `hnw` (dist ≤ modDev ⇒ dist=modDev).  Leg A now on the
    REAL `selectTruncEHModexpOf` gate; only geometric no-wrap/window-fit carried.
  - P3 (LOAD-BEARING canonical): `WeldedMaskingA2 pDeviant Sprop deficit := pDeviant ≤ Sprop+deficit`
    (Assumption 2 in the STATE-INFIDELITY form, CONSUMES Leg A's deficit) + ★★
    `ehWeldedEHSuccess_of_stateOverlap` (RENAMED cont.53 → `ehWeldedEHConditionalSuccess_of_stateOverlap`; it is
    CONDITIONAL, still carrying `hdeg` empirical + a free `idealGoodProb`): actual `ehWeldedGoodPairProbPlus ≥
    (1−(Sprop+ε/S))·2^{-(ℓ+m+2)}` where Leg A's `hDeficit` (discharged by `ehWeldedLinearDeficit_le`) + `hA2`
    (`WeldedMaskingA2`, consumes the deficit) + `hbornB` (`IdealBornEqLemma7Expr`, via `.floor`+degradation) are
    used — Leg A is load-bearing, but this is NOT closed success (see cont.53).  ⚠ SIBLING GE2021 reuse for Leg B
    is PROMISING but NOT YET WIRED to CFS/Gidney25 (its own convention/`EHWeldSetting`/no-wrap/aggregate-good-shape).
  12 `#verify_clean` (standard axioms); `lake env lean` both files exit 0; `lake build FormalRV.Shor.CFS` 8621
  GREEN; scan CLEAN.  ⚠ P2 (close Leg B = ideal-Born Born-marginal = `ehPlusLemma7Expr` via the `e=x+d·y` fibre
  rewrite) NOT done — it is a large (~2 KLOC) novel Fourier/change-of-basis proof requiring an IDEAL exact-target
  oracle + its two-register post-IQFT Born marginal; HONESTLY DEFERRED (not overclaimed, not half-attempted).
  Leg B stays the named `IdealBornEqLemma7Expr` premise; the concrete plan (ideal oracle → Born marginal →
  fibre rewrite → ehEPlus/ehBePlus match → floor) is the remaining milestone.  Did NOT do resource counting.
  **★★ FIX PASS #2 + Leg-B SCOPING (reviewer P0/P1/P3, cont. 53, kernel-clean; `lake build FormalRV.Shor.CFS`
  8621 GREEN; 13 `#verify_clean` {propext,Quot.sound,Classical.choice}; scan CLEAN).**  Reviewer flagged cont.52:
  the "canonical success" theorem still carried `hdeg : (1−pDeviant)·idealGoodProb ≤ ehWeldedGoodPairProbPlus`
  (ideal→actual event degradation, NOT proved) + a free `idealGoodProb:ℝ`, and Leg A quantified over arbitrary
  `xy : Fin Mexp → ℕ×ℕ` (not the canonical EH domain).  Fixes in `EHWeldedStateOverlap.lean`:
  - DOC/HONESTY: header now says ⚠ "SUCCESS IS NOT CLOSED"; RENAMED `ehWeldedEHStateOverlapSuccess_ge` →
    `ehWeldedEHSuccess_of_A2_smallness` (cont.52) and `ehWeldedEHSuccess_of_stateOverlap` →
    `ehWeldedEHConditionalSuccess_of_stateOverlap` (⚠ CONDITIONAL, carries `hdeg` empirical + free `idealGoodProb`;
    do NOT cite as closed).
  - ★ CANONICALISED Leg A: `ehCanonicalXY ℓ m` (div/mod bijection `Fin(2^(ℓ+m)·2^ℓ) ≃ Fin(2^(ℓ+m))×Fin(2^ℓ)`) +
    `ehWeldedLinearDeficit_canonical` — the welded linear deficit specialised to the ACTUAL EH input domain
    (x=e%2^(ℓ+m)<2^(ℓ+m), y=e/2^(ℓ+m)<2^ℓ discharged by `Nat.mod_lt`/`Nat.div_lt_of_lt_mul`), no arbitrary `xy`,
    no dup/omission.
  - LEG B DEEPLY SCOPED (5-agent workflow wqz162wfj): the SIBLING `Audit/GidneyEkera2021` stack is KERNEL-CLEAN
    (my earlier "sorry" alarm was a FALSE POSITIVE — the grep matched the docstring words "NO `sorry`") and ALREADY
    closes the ideal two-register Born marginal: `ehComposedCircuit_control_marginal_eq_groupFibreSum` (ideal Born
    = `groupFibreSum`) + `GoodGroupFibreSumBound_of_domination` (`#verify_clean`) under the `EHNoWrap` obligation
    `GroupDominatesEhProb`; `ehProb` = `ehPlusLemma7Expr` modulo plus/minus fibre convention.  So a CONCRETE
    `ehIdealGoodPairProbPlusBorn` + PROVEN FLOOR is REACHABLE by reuse.  NOT wired this round: the residual is
    (i) plus↔minus convention bridge, (ii) summed(→1/8)→per-pair, (iii) `EHWeldSetting`⇄CFS param match, (iv) the
    EXACT `= ehPlusLemma7Expr` equality (the ~600-line residue↔centered-phase Gauss-sum, genuinely absent — only
    `≥` domination exists) + cross-branch coupling to actively-changing files.  HONESTLY DEFERRED with the precise
    roadmap in `IdealBornEqLemma7Expr`'s docstring (not rushed into an unvalidated cross-convention weld = overclaim
    risk).  STILL OPEN (reviewer, unchanged): full syntactic state-overlap bridge over `uc_eval(Gate.toUCom …
    selectTruncEHModexpOf)`; Leg B equality; the ideal→actual event degradation (`hdeg`, empirical Assumption 2).
    Did NOT do resource counting.
  **★ FIX PASS #3 — canonical-domain rigor + stale-doc cleanup + VERIFIED Leg-B grounding (reviewer P0/P1,
  cont. 54, kernel-clean; 16 `#verify_clean`; `lake build FormalRV.Shor.CFS` 8621 GREEN; scan CLEAN).**  P0: fixed
  the stale in-file `ehWeldedEHSuccess_of_stateOverlap` reference (→ `_ConditionalSuccess_`); audit note says
  explicitly "SIBLING GE2021 reuse PROMISING but NOT YET WIRED".  P1: `ehCanonicalXY` made RIGOROUS —
  `_fst_lt`/`_snd_lt` (bounds), `_recompose` (`x+2^(ℓ+m)·y=e`, `Nat.mod_add_div`), `_injective` (no dup),
  `_surjective` (onto `Fin(2^(ℓ+m))×Fin(2^ℓ)`, no omission): the div/mod bijection is PROVEN, not asserted.
  VERIFIED Leg-B grounding (read the sibling directly): the sibling's OWN `groupFibreSum = ehCircuitMeasProb`
  residue→phase identity is ITSELF OPEN (`faithfulEHMeasurementWeld_of_fibre`'s `hfibre`, "must NOT be faked"),
  but the FLOOR route BYPASSES it — `GroupDominatesEhProb_of_noWrap` is VERIFIED `#verify_clean`
  (`EHNoWrapReindex`), so under the named `EHNoWrap` the ideal-Born floor IS soundly reusable.  Wiring to CFS
  still needs EXPLICIT bridges (EHWeldSetting-from-CFS, plus↔minus convention, `goodOutcomes`/`kPair`⇄
  `EHGoodPairPlus`, `EHNoWrap` carry) — DEFERRED (reviewer forbids assertion-wiring), roadmap in
  `IdealBornEqLemma7Expr` docstring.  Free `idealGoodProb` NOT yet eliminated.  Did NOT do resource counting.
  **★★★ FREE `idealGoodProb` ELIMINATED in a CONCRETE-floor route — sibling wired as PROVEN infrastructure
  (reviewer P2, cont. 55, kernel-clean; `lake build FormalRV.Shor.CFS` 8680 GREEN [+59 GE2021 dep jobs]; 4 new
  `#verify_clean`; scan CLEAN).**  NEW file `EHIdealBornFloorBridge.lean` (wired into `Shor/CFS.lean`; imports
  the sibling `EHNoWrapReindex`/`EHComposedCircuitWeld` + CFS `EHWeldedStateOverlap`).  KEY: read the sibling
  DIRECTLY and confirmed the floor route is SOUND & PROVEN — `GroupDominatesEhProb_of_noWrap` is `#verify_clean`
  (the stale "OPEN" docstring in `EkeraHastadFaithfulOracleWeld` is outdated; `EHNoWrapReindex` closed it), so
  under the named `EHNoWrap` (`2^(ℓ+m)+2^ℓ·d ≤ r`) the ideal EH Born good-event floor `1/8` is PROVEN.  Delivered:
  - ★ `ehIdealGroupGoodProbBorn S := ∑_{j∈goodOutcomes} groupGoodMeasProb S j` (CONCRETE, no free ℝ) +
    `ehIdealGroupGoodProbBorn_ge_eighth (hnw:EHNoWrap S) : 1/8 ≤ …` (= `faithfulEH_group_per_run_ge_eighth_of_domination
    S (GroupDominatesEhProb_of_noWrap S hnw)`, one-line SOUND reuse).
  - ★ `ehComposedGoodProbBorn` + `_ge_eighth` — the floor on the ACTUAL syntactic `ladderThenQFT` circuit
    (`composedGoodMeasProb`), mentions the real circuit object.
  - ★ `EHPlusMinusConventionBridge S cfsIdealPlus := ehIdealGroupGoodProbBorn S ≤ cfsIdealPlus` — the ONE
    remaining bridge, a CONCRETE provable `k`-reflection statement (sibling `EHGoodPair` `d·j+2^m·k` vs CFS
    `EHGoodPairPlus` `2^m·k−d·j`), NOT empirical, NOT a free ℝ, NOT assumed-by-naming.  `cfsIdealPlus_ge_eighth_of_conventionBridge`
    gives `1/8 ≤ cfsIdealPlus` from it.
  - ★★★ `ehWeldedEHConditionalSuccess_concreteLegB`: actual `ehWeldedGoodPairProbPlus … S.g S.N S.ℓ S.m S.d … ≥
    (1−(Sprop+ε/S))·(1/8)` — the FREE `idealGoodProb` is GONE (replaced by `cfsIdealPlus` whose floor is PROVEN
    via the sibling, PARAMETER bridge enforced STRUCTURALLY by using `S.g/S.N/S.ℓ/S.m/S.d` in the conclusion).
    Remaining premises, all NAMED & non-arbitrary: `hbridge` (convention math), `hnw` (`EHNoWrap`, number-theoretic),
    `hDeficit` (Leg A, dischargeable), `hA2`/`hdeg` (EMPIRICAL Assumption 2).  Still CONDITIONAL, but the arbitrary
    ideal probability + its PREMISED floor are GONE (floor now PROVEN).
  Did NOT do resource counting.  REMAINING: prove `EHPlusMinusConventionBridge` (the `k`-reflection algebra on
  predicate + Born amplitude); the full syntactic state-overlap bridge; empirical `hdeg`.
  **★★★ FREE `cfsIdealPlus : ℝ` ELIMINATED + `k`-reflection PREDICATE BRIDGE & OUTCOME-SET EQUALITY PROVED
  (reviewer P0/P1/P2/P3/P4, cont. 56, kernel-clean; `lake build FormalRV.Shor.CFS` 8680 GREEN; 7 `#verify_clean`
  {propext,Quot.sound,Classical.choice}; scan CLEAN).**  Reviewer flagged cont.55: the free
  `IdealBornEqLemma7Expr idealGoodProb` was gone but a NEW free real `cfsIdealPlus : ℝ` remained, and
  `EHPlusMinusConventionBridge` was just `ehIdealGroupGoodProbBorn ≤ cfsIdealPlus` (placeholder to a free real,
  not a concrete plus Born).  Fixes (all in `EHIdealBornFloorBridge.lean`):
  - P1 CONCRETE PLUS EVENT: `ehCfsGoodOutcomesPlus`/`ehCfsKPairPlus`/`ehCfsGroupGoodMeasProbPlus` (mirror the
    sibling `goodOutcomes`/`kPair`/`groupGoodMeasProb` but with `EHGoodPairPlus`) + `ehCfsIdealPlusGoodProbBorn
    S := ∑_{j∈ehCfsGoodOutcomesPlus} ehCfsGroupGoodMeasProbPlus S j` — a CONCRETE, inspectable real (NOT a free
    `ℝ`).
  - P3 `k`-REFLECTION PROVED (pure `Int.bmod` algebra, no amplitude content): `kReflect ℓ k := (2^ℓ−k)%2^ℓ`,
    `kReflect_involutive`; ★ `abs_bmod_neg` (`|bmod(−a)|=|bmod a|` via `Int.neg_bmod`+`split_ifs`); ★★
    `ehGoodPair_kReflect_iff_ehGoodPairPlus` (`EHGoodPair m ℓ d j (kReflect ℓ k) ↔ EHGoodPairPlus ℓ m d j k`;
    the two `bmod` args are negatives mod `2^(ℓ+m)` [`Int.modEq_iff_dvd` case k=0/k>0], `Int.emod_bmod`+`hmod`
    ⇒ bmod-equal, then `abs_bmod_neg`); ★★ `ehCfsGoodOutcomesPlus_eq` (`ehCfsGoodOutcomesPlus = goodOutcomes` —
    the first-register good-`j` sets COINCIDE, via the predicate bridge + involution + `Finset.filter_congr`).
  - P2 CONCRETE↔CONCRETE bridge: `EHPlusMinusConventionBridge S := ehIdealGroupGoodProbBorn S ≤
    ehCfsIdealPlusGoodProbBorn S` (both CONCRETE, no free real) + `ehCfsIdealPlusGoodProbBorn_ge_eighth_of_conventionBridge`.
  - P4: `ehWeldedEHConditionalSuccess_concreteLegB` now uses `ehCfsIdealPlusGoodProbBorn S` (NO free ideal real);
    `hdeg` is `(1−pDeviant)·ehCfsIdealPlusGoodProbBorn S ≤ ehWeldedGoodPairProbPlus … S.g S.N S.ℓ S.m S.d …`.
  NET: NO free ideal real remains.  Because the good-outcome SETS coincide (proven), the bridge is REDUCED to
  the per-outcome FIBRE domination `groupFibreSum S j (kPair j) ≤ groupFibreSum S j (kPairPlus j)` (the Born
  amplitude at the two good partners) — a concrete provable statement, DEFERRED (the last reflection step).
  REMAINING: that fibre domination; the full syntactic state-overlap bridge; empirical `hdeg` (Assumption 2).
  Did NOT do resource counting.
  **⚠ HONEST CORRECTION — the cont.56 "fibre-domination reduction" was WRONG; switched to ALL-PAIR event +
  isolated the TARGET-INVERSE reflection (reviewer, cont. 57, kernel-clean; `lake build FormalRV.Shor.CFS` 8680
  GREEN; 7 `#verify_clean`; scan CLEAN).**  Reviewer caught: `ehCfsKPairPlus` is a `Classical.choose` partner NOT
  known to equal `kReflect (kPair …)`, so cont.56's claim "the bridge reduces to `groupFibreSum j (kPair j) ≤
  groupFibreSum j (kPairPlus j)`" was unjustified.  DEEPER (found by reading the defs): the sibling `groupFibreSum`
  is the Born marginal of the MINUS target `ehModexpGroupTarget = g^{x−d·y}` (a valid `EHWeldSetting` FORCES
  `y_inv=(g^d)⁻¹`); under no-wrap `groupFibreSum S j k = ehProb ℓ m d j k` (MINUS phase, via
  `EHNoWrapReindex.groupFibreSum_eq_ehCircuitMeasProb_of_noWrap` + `ehCircuitMeasProb_eq_ehProb`, both
  `#verify_clean`), and plus-good `(j,k)` are NOT minus-good — so the per-pair floor does NOT transfer by the
  `k`-partner reflection alone.  Fixes:
  - DELETED the misleading `Classical.choose` objects (`ehCfsKPairPlus`/`_good`/`_lt`, `ehCfsGroupGoodMeasProbPlus`,
    `ehCfsIdealPlusGoodProbBorn`) per delete-misleading policy.
  - ★ `ehCfsIdealPlusGoodPairProbBornAll S := ∑ j:Fin(2^(S.ℓ+S.m)) ∑ k:Fin(2^S.ℓ), if EHGoodPairPlus … then
    groupFibreSum S j.val k.val j.isLt k.isLt else 0` — the ALL-PAIR CFS plus event (SAME shape as
    `ehWeldedGoodPairProbPlus`, no `Classical.choose`, no free ℝ).
  - KEPT the PROVEN pieces: `kReflect`/`_involutive`, `abs_bmod_neg`, `ehGoodPair_kReflect_iff_ehGoodPairPlus`
    (predicate bridge), `ehCfsGoodOutcomesPlus_eq` (good-`j` sets coincide) — all pure `Int.bmod`, genuinely
    reusable.
  - `EHPlusMinusConventionBridge S := ehIdealGroupGoodProbBorn S ≤ ehCfsIdealPlusGoodPairProbBornAll S`
    (concrete↔concrete premise) + `ehCfsIdealPlusGoodPairProbBornAll_ge_eighth_of_bridge` + restated
    `ehWeldedEHConditionalSuccess_concreteLegB` on the all-pair event.  ⚠ Docstrings now HONESTLY state the
    bridge needs the TARGET-INVERSE amplitude reflection (reindex inside `fiberCtrl`, conjugate QFT kernel +
    invert group target), NOT the partner reflection.  NO free ideal real remains.
  REMAINING: the target-inverse amplitude reflection (discharges `EHPlusMinusConventionBridge`); full syntactic
  state-overlap; empirical `hdeg`.  Did NOT do resource counting.
  **★★★ PIVOT TO DIRECT-PLUS + INTEGER-MODEL FLOOR PROVED on the RIGHT convention (reviewer, cont. 58,
  kernel-clean; `lake build FormalRV.Shor.CFS` 8681 GREEN; 3 `#verify_clean`; scan CLEAN).**  Reviewer's
  strategic catch: `ehMinusFibrePlusGoodPairProbBornAll` sums the sibling MINUS-target `groupFibreSum` over
  plus-good events — cross-convention limbo; STOP the minus→plus bridge, decide the convention and build a TRUE
  plus-target Born.  CONFIRMED from the paper (main.tex:832,835): Gidney uses `h = g^{N−1} = g^d`, target
  `g^x·h^y = g^{x+d·y}` = DIRECT-PLUS (matches CFS `ehCfsTarget`/`ehWeldedGoodPairProbPlus`; the sibling GE2021
  is inverse-base MINUS — a valid `EHWeldSetting` FORCES `y_inv=(g^d)⁻¹`).  So `ehMinusFibre…`/`EHPlusMinusConventionBridge`
  are AUXILIARY/off-line (renamed + header marked).  A 5-agent workflow (wvpd5xu1h) scoped the direct-plus circuit
  floor at ~270–320 lines / 2–3 rounds (hardest = the phase-centering `ehCircuitMeasProbPlus = ehProbPlus` +
  the QFT-marginal-to-integer-model reindex).  DELIVERED the SELF-CONTAINED, ACHIEVABLE half — NEW file
  `EHDirectPlusBornFloor.lean` (wired):
  - `ehProbPlus ℓ m d j k := ehPlusLemma7Expr ℓ m d (Int.bmod(2^m·k − d·j, 2^(ℓ+m)))` (direct-plus EH measurement
    expression at outcome `(j,k)`).
  - `ehProbPlus_ge_of_good` — per-good-pair floor `2^{-(ℓ+m+2)}` = DIRECT instantiation of `ehPlusLemma7Expr_lower`
    (= `ekera_lemma7_unconditional_plus`), NO reflection.
  - ★★★ `ehPlusIntegerModelGoodProb_ge_eighth : 1/8 ≤ ∑_{j plus-good} ehProbPlus j (kPairPlus j)` — the plus-convention
    analogue of the sibling `ehShor_per_run_ge_eighth`, via count `2^{ℓ+m-1} ≤ card` (`count_good_pairs_lower_bound_general`
    [EkeraCombinatorics] + the PROVEN `ehCfsGoodOutcomesPlus_eq`) × per-pair floor = `2^{-3}=1/8`.  On the RIGHT
    convention, self-contained, NO minus/plus limbo, NO `Classical.choose` amplitude issue (integer model).
  REMAINING (the CIRCUIT half, the deep analytic remainder): `groupFibreSumPlus` over `ehCfsTarget` +
  `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` + `ehCircuitMeasProbPlus = ehProbPlus` (mirror
  `EHNoWrapReindex`/`EkeraHastadCircuit` for the plus target, ~250 lines; reuse `ehCfsTarget_fibre_iff_residue_direct`
  [proven], the generic QFT engine, `int_eq_of_modEq_of_window`).  Then the bridge is GONE (no premise).  Also:
  full syntactic state-overlap; empirical `hdeg`.  Did NOT do resource counting.
  **★★★ DIRECT-PLUS CIRCUIT BORN = EXPRESSION + CONCRETE BORN FLOOR PROVED (reviewer, cont. 59, kernel-clean;
  `lake build FormalRV.Shor.CFS` 8682 GREEN; 7 `#verify_clean`; scan CLEAN).**  Closed the CIRCUIT/phase-algebra
  half of the direct-plus pipeline.  NEW file `EHDirectPlusCircuitBorn.lean` (wired) mirrors
  `Audit.Gidney2025.EkeraHastadCircuit.ehCircuitMeasProb_eq_ehProb` on the DIRECT-PLUS target, reusing the
  target-GENERIC QFT engine (`qft2MeasProb`/`qft2FiberAmp`/`ehKernel_combine`):
  - `ehTargetPlus d x y := x + y·d` (integer target); `ehCircuitMeasProbPlus := qft2MeasProb (ℓ+m) ℓ (ehInput)
    (ehTargetPlus d) (ehEPlus ℓ m d) j k` — a CONCRETE two-register-QFT Born probability (NOT expression, NOT
    free real).
  - `ehCircuit_fiberAmpPlus_eq` / `ehFiber_reindexPlus` (fibre `x = e−b·d` → `ehBePlus`) / `ehFiberNormSq_rawPlus`
    / ★ `ehPhase_normSqPlus` (the hard phase-centering: `c = cresid(2^m·k−d·j)`, `b`-part `b·(2^m·k−d·j) =
    b·(c+2^(ℓ+m)·s)`; mirror of `ehPhase_normSq` with the plus substitutions — verified).
  - ★★★ `ehCircuitMeasProbPlus_eq_ehProbPlus` — the CONCRETE circuit Born EQUALS the analysed `ehProbPlus`
    (= `ehPlusLemma7Expr`); `simp only [cresid]` closes cresid=Int.bmod.
  - ★★★ `ehCircuitPlus_per_run_ge_eighth : 1/8 ≤ ∑_{j plus-good} ehCircuitMeasProbPlus j (kPairPlus j)` — the
    `≥1/8` good-outcome floor on the CONCRETE circuit Born object (= circuit=expression + `ehPlusIntegerModelGoodProb_ge_eighth`).
    The plus analogue of `ehCircuit_per_run_ge_eighth`.
  ⚠ SCOPE (honest): `ehTargetPlus` is the INTEGER target `x+y·d` (ideal EH circuit, 1702.00249 l.408–451) — a
  CONCRETE Born object but NOT yet the actual welded `ehWeldedGoodPairProbPlus`/`ehPeriodFindingCircuitBR`
  (masked/truncated group oracle).  REMAINING: (a) the no-wrap reindex `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap`
  (integer target → GROUP target `g^{x+d·y}mod N`, mirror `EHNoWrapReindex`); (b) connect the ideal group circuit
  to the actual masked/truncated welded oracle (state-overlap + `hdeg`).  Did NOT do resource counting.
  **★★★ DIRECT-PLUS GROUP-TARGET BORN FLOOR (`≥ 1/8`) PROVED — remaining piece (a) CLOSED (reviewer, cont. 60,
  kernel-clean; `lake build FormalRV.Shor.CFS` 8683 GREEN; 10 `#verify_clean`; scan CLEAN).**  Two files:
  - `EHDirectPlusCircuitBorn.lean` +`ehCircuitPlusGoodPairProbAll` / `_ge_eighth` — the ALL-PAIR ideal integer
    circuit Born floor (welded-marginal shape, NO chosen-`k`; via `Finset.single_le_sum` + `sum_le_sum_of_subset_of_nonneg`
    + `Fin.sum_univ_eq_sum_range`).  Removes the `kPairPlus` chosen-`k` shape from the main line.
  - NEW `EHDirectPlusNoWrapReindex.lean` (wired) — the DIRECT-PLUS **GROUP** no-wrap reindex, plus mirror of
    `Audit/GidneyEkera2021/EHNoWrapReindex.lean` on `ehCfsTarget g h N = g^{x+d·y}mod N` (EXPLICIT loose params
    `ℓ m d g h N bits r` with `h ≡ g^d [MOD N]`, NOT `EHWeldSetting` which forces minus/inverse-base):
    * `fiberCtrl_eq_conj_of_fibre_eq_gen` — target-GENERIC copy of the sibling conj helper param'd by `f:ℕ→ℕ→ℤ`
      (sibling hard-wires the MINUS `ehTarget d`; cannot edit it).  ★ `group_fiberCtrl_eq_conj_of_noWrapPlus`
      + `group_fiberCtrl_eq_zero_off_imagePlus` (via `ehCfsTarget_fibre_iff_residue_direct` [EHFibreResidue,
      PROVEN] + `noWrapPlus_residue_filter_eq` + `ehResidueTargetDirect_modEq`).
    * ★★★ `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` — the ACTUAL group-oracle Born marginal
      `groupFibreSumPlus` (`∑ i:Fin(2^bits) ‖fiberCtrl … (ehCfsTarget) …‖²`) EQUALS the concrete integer-circuit
      Born `ehCircuitMeasProbPlus`, under plus no-wrap `2^(ℓ+m)+2^ℓ·d ≤ r`.  SIMPLER than minus (summation set IS
      the window `ehEPlus`, no 2nd off-window `sum_subset`); `sum_subset` off-image + `sum_image` (grpIdxPlus inj
      via `gpow_mod_eq_injective_on_residues_of_minimal` + `int_eq_of_modEq_of_window`) + per-fibre conj +`normSq_conj`.
    * ★★★ `ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap` — **`≥ 1/8` FLOOR ON THE GROUP-TARGET BORN OBJECT**
      (a genuine group-element two-register-QFT measurement probability of `ehCfsTarget = g^x·h^y mod N`; NOT an
      integer model, NOT an expression, NOT a free real, NO chosen-`k`).  Via reindex + `ehCircuitPlusGoodPairProbAll_ge_eighth`.
    * `ehWeldedEHConditionalSuccess_directPlusGroupLegB` — conditional welded theorem using the GROUP ideal floor;
      NO `EHPlusMinusConventionBridge`, NO sibling minus.  Reaches actual `ehWeldedGoodPairProbPlus` but CONDITIONAL
      on empirical `hdeg` (Assumption 2) + Leg-A deficit.
  CLASSIFICATION (reviewer's a/b/c/d ask): item-1 floor = (b) ideal integer QFT Born; group floor
  `ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap` = **(c) ideal GROUP-target Born**; conditional
  `_directPlusGroupLegB` reaches (d) actual welded `ehWeldedGoodPairProbPlus` but only CONDITIONALLY (empirical
  `hdeg`).  REMAINING: discharge `hdeg` (empirical Assumption 2) + full syntactic state-overlap.  Still no resource
  counting.
- **⚠ DIRECTION CORRECTION (reviewer, cont. 29).**  Gidney 2025's ACTUAL period-finding layer is
  Ekerå–Håstad with TWO exponent registers computing `g^x·h^y mod N` (main.tex l.822–856: `x` width
  `n/2+⌈n/(2s)⌉`, `y` width `⌈n/(2s)⌉`), NOT the pedagogical single-register `g^e`.  The one-register
  Dirichlet peak path below is therefore at best a SIMPLIFIED-VARIANT helper, NOT the real algorithm.
  `qpeBRUnif_orbit_sum` in particular is a LOCAL ALGEBRA HELPER over a HAND-SUPPLIED image set — it is
  NOT a proved fibre of the welded marginal (`..._rawExp_marginal_fibre`).  New direction: build the
  two-register EH target/oracle in CFS and bridge it to the existing EH probability machinery
  (`EkeraLemma7.ekera_lemma7_unconditional`, `GroupResidue`, `ShortDLPPeakLaw`, `EkeraSuccess`) and the
  sibling `Audit/GidneyEkera2021/*EH*` exact-coset marginal — see `EHCfsTarget`, `EHTruncReadout` below.
- **EH two-register target layer (cont. 29, NEW; conventions fixed cont. 30).**  `EHCfsTarget.ehCfsTarget
  g h N x y := (g^x·h^y)%N` — the two-register EH target — with TWO reductions to a single power of `g`,
  one per literature convention: `ehCfsTarget_eq_gpow_direct` (**Gidney 2025 DIRECT convention** `h ≡ g^d`,
  `h = g^(N-1)`: `= g^(x+d·y)%N`, combined exponent `E = x+d·y` — literally Gidney-faithful, and the form
  the welded circuit reads out) and `ehCfsTarget_eq_gpow` (**EH 1702.00249 INVERSE-BASE `[-b]` variant**
  `y_inv=g^{-d}`: `= g^(x+d·y·(r-1))%N ≡ x−d·y mod r`, via `GroupResidue.groupTarget_eq_gpow`) +
  `ehCfsTarget_residue_class`.  (Earlier "paper-faithful" was ambiguous: the sign of `y`'s contribution
  differs between the two conventions; both are now provided and clearly labelled.)  `EHTruncReadout.
  truncReadoutForValue` (the reviewer's value-parametric `truncStepsForValue`: the residue-value slot of
  the single-register masked readout, exposed) with `truncCleanReadout_eq_forValue` (single-register =
  special case `V=modexpProd`) and `ehTruncReadout := truncReadoutForValue …(ehCfsTarget …)`.  Kernel-clean.
- **Corrected peak-law success-transfer — SUPERSEDED HELPER (one-register).**  DONE: (analytic form)
  `qpeBRBranchCoeff_eq_exp` = `amp e·(1/√W)·(1/√2^m)·exp(-2πi·(e mod 2^m)·y/2^m)` (the `Framework.qpe_amp`
  kernel); (ORBIT RECOGNITION — local helper only) `qpeBRUnif_orbit_sum`: under an EXPLICIT orbit-fibre
  hypothesis (contributing branches `= {(e₀+j·r, s(j), y0) | j<L}`, `hinj` its injectivity — NO
  `L=2^m/r` divisibility assumed, NO peak, and NOT a proved fibre of the real marginal), the
  uniform-amplitude fibre coefficient sum `= const · ∑_{j<L} exp(-2πi·(e₀+j·r)·y0/2^m)` — the
  standard finite geometric/Dirichlet sum.  STILL OPEN: (2) the PEAK lower bound on `|∑_{j<L} exp(…)|²` —
  the Dirichlet-kernel analysis / period-finding↔eigenstate-QPE Fourier duality connecting the STRIDED orbit
  sum to `Framework.qpe_prob_peak_bound` (`|2^m·θ−y|≤1/2⇒≥4/π²`) / `QPEPeakLaw.cfs_qft_peak_law_concrete`
  (`≥4/(π²r)`, but stated for `prob_partial_meas` on a leading-register ideal state, not the middle-register
  `rawExpMarginalProb` — needs a state/observable bridge); (3) the MASKING step — a REAL measurement-
  perturbation lemma (fidelity/overlap ⇒ event-probability bound), NOT a naive subtraction of
  `masked_infidelity_sq_le` (which does not by itself justify subtracting that constant from a probability;
  if the transferred bound gains a `√` or a factor, state it honestly) + Ekerå `EkeraSuccess`.  Discipline:
  every welded step's LHS stays `rawExpMarginalProb` of `uc_eval(maskedPeriodFindingCircuitOfBR)·input`.
  (The partial-trace reduced density is likewise not built.)
- **Efficiency.**  `selectModexp` / `selectTruncModexp` are `2^m`-branch brute-force SELECTs (resource
  EXPONENTIAL in `m`); the paper-efficient coherent oracle (per-`|e⟩`-bit controlled arithmetic,
  `O(m·poly)`) is unbuilt.
- **Paper-efficient parameters.** Level 1 is full-width (`accBits ≳ len L`), not the paper's `f`-bit
  accumulator (`f = 33`, main.tex:1166).
- **Paper loop4 as a circuit / its resource row.** `loop4Routed` is one controlled modular add per
  residue bit; the paper's windowed lookup/subtract/add-back/phaseup loop4 (main.tex:1061) is not
  built, so the loop4 T-count here is not the paper's row.
- **Paper dlog optimization as a circuit.** `residueFold` is direct per-prime windowed modular
  multiplication over `m` bits; the dlog-addition (loop1) / compression mod `p−1` (loop2) / small
  exponentiation (loop3) optimization (main.tex:879) is only value-level in `DiscreteLogReduction`,
  not welded.
- **Small-prime set with small `Δ_N(L)` (Assumption 1 — the number-theoretic conjecture).** The
  welded-circuit bound above is `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t` with `Δ_N(L)` EXPLICIT (both
  halves now proved on the gate: truncation `A·2^t`, wraparound `A·Δ_N(L)`).  The NORMALIZED form is
  now derived (`Gidney25AssumptionBridge`): given the cleared deviation clause `Δ_N(L)·2^f < N` and
  `2^t·2^f ≤ N`, `gidney25TruncModexp_normalized_bound` gives `Δ_N(g^e mod N, Ṽ≪t)/N ≤ 2·A/2^f` (the
  paper's `O(A·2^{-f})`, eq:deviated-sum-2).  It is threaded under Assumption 1 NON-VACUOUSLY:
  `gidney25TruncModexp_normalized_bound_of_witness` takes a concrete prime set + a table contract ONLY
  for that set; `gidney25TruncModexp_normalized_bound_of_assumption` threads a
  `SmallPrimeRNSModulusExists N m f ℓ` witness (+ `ℓ+1 ≤ bits`) with a table contract that provides SOME
  inverse table PER prime set (`∃ ainvss`, may depend on the set — NOT one fixed table for all, which
  would be vacuous), carrying ONLY the invertibility; the register-fit `2·pₛ ≤ 2^bits` is DERIVED from
  the `ℓ`-bit clause via `two_mul_le_two_pow_of_lt` (size separated from table existence);
  `gidney25TruncModexp_normalized_pointwise_of_witness`
  fixes ONE prime set and proves the bound `∀ e < 2^m` with `e`-dependent tables made explicit
  (`ainvssOf`); `gidney25_approx_periodic_explicit_modulus_dev` feeds the per-`e` welded deviation into
  the BOUNDED-domain `ApproxPeriodFinding.approx_periodic_on_range` (a thin corollary of the reusable
  endpoint lemma `approx_periodic_endpoints`) to get approximate periodicity
  `Δ_N(f̃(e+y·r), f̃(e)) ≤ 2·(A·Δ_N(L)+A·2^t)` (eq:438) on the ACTUAL gate read-outs over `e, e+y·r < 2^m`
  (`g^r ≡ 1`), keeping `Δ_N(L)` explicit (needs only `h2t`, no Assumption-1 clause); and
  `gidney25_approx_periodic_normalized_of_witness` gives its normalized `≤ 4·A/2^f` corollary (`4 = 2
  endpoints × 2·A/2^f`).  What stays OPEN is the CONJECTURE itself — the existence / random-search of the `ℓ`-bit
  prime set (Assumption 1, main.tex:346, CARRIED as `hassume`, no theorem proves
  `SmallPrimeRNSModulusExists`) — plus the (satisfiable, carried) per-`pset` table contract.  NOTE: the
  older `cfs_capstone_under_rns_modulus`'s `∀`-prime-set fixed-table `hfit` is a vacuity risk and is
  deliberately NOT copied into these new theorems.
- **Masked QPE success (M3/M4).** The infidelity → perturbed-peak-law → dlog-recovery chain on the
  actual masked post-measurement state is not connected to this circuit.
