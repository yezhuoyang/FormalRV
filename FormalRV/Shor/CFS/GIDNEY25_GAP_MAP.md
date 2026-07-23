# Gidney 2025 (arXiv:2505.15917) — Verified Gap Map

**Paper:** C. Gidney, *How to factor 2048-bit RSA integers with less than a million noisy qubits* (2505.15917).
**Scope:** the CFS coherent-modexp / Ekerå–Håstad formalization line under `FormalRV/Shor/CFS/` plus the
physical audit under `FormalRV/Audit/Gidney2025/`. This map is **only** about Gidney 2025 — the GE2021
(8-hour RSA) and CainXu2026 lines are separate programs tracked elsewhere and are **not** counted here.

**Method.** Every "proven / assumed / open" below was produced by a grounded, adversarial per-layer audit
(2026-07-12): one finder per layer scoped to its files, then a verify stage that re-ran `lean_verify` on
each headline **and** read its signature to expose load-bearing hypotheses (so a green axiom check cannot
launder an `Assumption 2` / ideal-QFT / no-wrap / abstract-oracle premise into a false "closed").

**Legend.**
- **CLOSED** — a real theorem, axiom-clean, with **no load-bearing hypothesis** (only mechanical circuit
  side-conditions: positivity, register fit, modular-inverse witnesses).
- **ASSUMED** — a real, axiom-clean theorem exists, but its headline claim rests on a **load-bearing
  hypothesis** (assumes-the-conclusion / paper Assumption 2 / ideal distribution / unconstructed state).
- **PARTIAL** — some genuine pieces proven, but the paper-faithful whole is not assembled.
- Axiom-clean = axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}; `[]` = fully constructive.

---

## Layer S — Coherent modexp oracle (GAP 1) — **CLOSED** ✅

The single most important structural inconsistency from the original paper-vs-formalization audit — the
semantic chain applying to an *exponential* SELECT stand-in rather than a *polynomial* coherent oracle — is
closed.

| Object | File:line | Axioms | Verdict |
|---|---|---|---|
| `ehCoherentModexpOracle2_seed_bridge` | `CombineExpBridgeCapstone.lean:121` | **`[]`** | unconditional-clean |
| `hstage''` (full-wire stage equality) | `CombineExpBridgeCapstone.lean:23` | `[]` | unconditional-clean |
| `coherentResidueVec_eq_shiftResidueFold_seed` | `CoherentResidueFullwire.lean:69` | `[]` | unconditional-clean |
| `selectTruncEHModexpOf_seed_eq_gidney25` | `EHEfficientModexpOracle.lean:45` | clean | unconditional-clean |
| `ehCoherentModexpOracle2` (def) | `CombineExpBridgeCapstone.lean:110` | — | real gate |
| `selectTruncEHModexpOf` (def, RHS) | `SelectTruncEHModexp.lean:73` | — | real SELECT |

**Proven.** On the physical seed `selectTruncSeedInput`, the layout-reconciled **polynomial** coherent
oracle `ehCoherentModexpOracle2 = ehResidueStage ; loop4Routed`, where
`ehResidueStage = combineExp ; gatherExp ; coherentResidueVec ; gatherExp ; uncombineExp`, equals the real
exponential Ekerå–Håstad SELECT `selectTruncEHModexpOf`, **unconditionally** (no `hstage`, no
`CoherentResidueVecEqResidueFoldSeed`, no assumed `applyNat`-agreement) and axiom-clean (`[]`). Every
constituent is a concrete reversible `Gate` (Cuccaro controlled-add fold, SWAP-permutation `gatherExp`,
`shiftGate` fold of `coherentResidueSeq`, `loop4Routed`) — no abstract/opaque oracle on either side. The
oracle provably reads the **combined exponent** `E = x + d·y`.

**Remaining hypotheses (NOT load-bearing).** `hlayout, hdisj, hMle, hM, hnumP, hw, hbits, haccBits, h2t, he`
are register-disjointness/positivity/fit bounds; `hwrap : combinedExp nx d e < 2^M` is a Cuccaro
accumulator no-overflow bound (**not** the EH order-size no-wrap premise); `hP/hPf` assert genuine
modular-inverse witnesses uncomputing the residue multiplications. All are mechanical circuit
side-conditions per the audit rubric.

**Open (deferred to other layers/gaps).** Number-theoretic discharge of `hP/hPf` for actual RSA primes;
the superposition/linearity lift and masked-QPE success (Layer D); a resource count on *this* object
(Layer R); physical/QEC (Layer P). This layer is a **per-seed** `applyNat` equality — semantic correctness
of the arithmetic, not success probability.

---

## Layer D — Deviation / Born marginal / QPE / end-to-end success — **ASSUMED**

Genuine, axiom-clean pieces exist, but **every end-to-end success theorem is conditional**.

**Genuinely proven (axiom-clean, unconditional):**
- **Deviation bound** — the actual welded truncated/masked readout deviates from `g^e mod N` (and the
  two-register EH target `(g^x h^y) mod N`) by `≤ A·Δ_N(L) + A·2^t`, matching paper eq:deviated-sum-2; the
  `A·Δ_N(L)` mod-L wraparound is proven **not** zero, Assumption 1 carried explicitly
  (`Gidney25DeviationBridge.lean:401`, `EHMaskedDeviation.lean:237`).
- **Real Born marginals on the actual welded circuit** — `ehPeriodFindingCircuitBR_rawTwoReg_marginal`
  (`EHTwoRegBornMarginal.lean:231`) and `maskedPeriodFindingCircuitOfBR_rawExp_marginal`
  (`CoherentMaskedQPEFixed.lean:398`) are phase-preserving fibre sums (interference retained,
  unitarity-conserved) — genuine marginal **identities**, not success bounds.
- **Endianness obstruction** identified and fixed (`CoherentMaskedQPESuccess.lean:183` documents that the
  un-reversed circuit's IQFT reads `bitReverseVal m e`, blocking the AP peak law; the bit-reversal fix makes
  the register value exactly `e`).
- **Ekerå-2023 two-factor logic** — `successProb ≥ ekeraGoodFactor·ekeraBalancedFactor` with both ideal
  Lemma 1 and Lemma 2 discharged internally on the τ route (`EkeraSuccess.lean:171`,
  `EHWeldedEndToEndTau.lean` `IdealLemma1TauPlus_closed`/`IdealLemma2BalancedPlus_closed`).
- **Shot-failure minimization** `min_{S>0}(S + ε/S) = 2√ε` (`SuccessMinimization.lean:43`), and the
  **deterministic** Ekerå–Håstad factor recovery (`p·(d−p+2)=N`), fully concrete.

**Load-bearing assumptions (why success is ASSUMED):**
- **Gidney Assumption 2** (`Gidney25WeldedAssumption2EH` `EHWeldedAssumption2.lean:80`;
  `Gidney25A2SuccessTransferEHtau` `EHWeldedEndToEndTau.lean:90`): a one-field `Prop` whose `transfer` field
  **is essentially the conclusion** — an ideal→actual masked-measurement-stability transfer bounding the
  actual welded good-pair / τ-success mass. The file documents (Step-2 fork) that no ideal state close to
  the truncated readout is constructible, so it is genuinely assumed.
- **no-wrap** `hnwR : 2^(ℓ+m) + 2^ℓ·d ≤ r` (order-size lower bound on the order `r`), needed for the proven
  ≥1/8 group Born floor that seeds the Assumption-2 capstone.
- **Abstract `EkeraDLPSuccess` witness** — in `cfs_correctness_capstone` (`Capstone.lean:72`) and
  `ekera_success_to_factors` (`EkeraSuccess.lean:213`), `successProb/measProb/condGood/balancedJ` are free
  structure fields **not pinned to the circuit**; the spine→success link is the documented unbuilt seam.

**Every end-to-end theorem is `clean-but-conditional`:** `gidney25_welded_EH_end_to_end_under_Assumption2`
(`EHWeldedEndToEnd.lean:60`), `..._semantic_success_under_Assumption2` (`EHWeldedAssumption2.lean:94`),
`..._via_ideal_tau_L1L2Lclosed` (`EHWeldedEndToEndTau.lean:170`), `cfs_correctness_capstone` — all axiom-clean,
all carrying a load-bearing premise. **0/6 unconditional.**

**Open.** Masked-QPE **success** on the actual CFS circuit is not proven (only marginal identities); the IQFT
**peak law** connecting the measured marginal to dlog/period recovery is unbuilt (`CoherentMaskedQPE.lean:42`);
the real Born marginals are **not** connected to the abstract Ekerå witness; the only unconditional quantum
success statement (`cfs_shor_semantic_correctness` `SemanticClosure.lean:101`) is **textbook Shor on a carried
`ModMulImpl` oracle**, not the CFS masked/truncated welded EH circuit (residue-oracle→QPE fusion admitted as
an open classical seam).

---

## Layer R — Resource / Toffoli count (GAP 2) — **OPEN** (partial pieces)

**Proven (axiom-clean, exact counts on real gates):**
- `loop4Routed_tcount = steps.length·(70·(bits+1)+14)` (`Loop4Accumulate.lean:336`).
- `residueFold_toffoli = numP·(m·numWin·(16·w·2^w + 16·bits))` (`ResidueFold.lean:82`).
- `residueGate_verified` — couples semantic value **and** Toffoli count on the **same** register gate
  (`ResidueGate.lean:55`); `gidney25ApproxModexp_tcount` on the fixed-e skeleton (`Gidney25Modexp.lean:87`).
- Counts reuse the shared verified adder/multiplier count APIs — no paper-local count framework.

**Why GAP 2 is OPEN:**
- **No** tcount/toffoliCount theorem exists on the full coherent oracle `ehCoherentModexpOracle2` (the object
  carrying the semantic bridge) or on `ehResidueStage` — repo-wide grep returns zero. Resource is **not**
  counted on the same object as the semantic correctness.
- The **`≈6.5×10⁹ Toffoli`** figure (`EHEfficientModexpOracle.lean:18`) is a **doc comment, not a theorem**;
  `PROOF_DEPENDENCIES.md:104` itself states it is a grid-scan output, never a theorem conclusion.
- The counted circuit is the **direct controlled-modmult / unwindowed skeleton**, a **different circuit** from
  the paper's resource-defining **dlog windowed lookup-add loop1** (which was built then **retired/deleted**
  because its residue-stage equality was false at `numP ≥ 1`, `EHEfficientModexpOracle.lean:21`). By the files'
  own headers, the counted circuits **provably cannot reproduce** the paper's count.
- The SELECT side `selectTruncEHModexpOf_tcount` (`SelectTruncEHModexp.lean:119`) is an **exponential** sum over
  `2^(nx+ny)` branches — the multiplexer cost, not the paper's polynomial count.

**What GAP 2 needs:** build the paper's windowed dlog `loop1` arithmetic and prove it (a) computes the same
value as this oracle and (b) has the paper's windowed resource cost on the **same object** the semantic bridge
holds — reproducing (or honestly bounding) the ~6.5×10⁹ Toffoli figure as a **theorem**.

---

## Layer A — Input state / Assumption 2 physical state (GAP 3) — **ASSUMED**

**Proven (axiom-clean):** the A2 input is a concrete, explicit, **normalized** superposition
(`ehWeldedActualState_normSq_eq_one` `EHCommonHilbertBridge.lean:258`); the actual-side event equalities are
**genuinely discharged** by real reindex (`ehWeldedTauSuccessMass_eq_eventProb` `EHWeldedA2Transfer.lean:173`);
the seed readout on the concrete basis input is proven (`selectTruncEHModexpOf_seed_readout`
`SelectTruncEHModexp.lean:209`); the Cauchy–Schwarz **stability algebra** behind the A2 transfer is real, not a
black box; Leg-A masked-window overlap deficit is grounded in the gate's proven deviation.

**Why GAP 3 is ASSUMED:**
- The A2 superposition is a **hand-written vector fed to `uc_eval`** — there is **no state-prep circuit**
  preparing it from `|0…0⟩` anywhere in scope (contrast the GE2021 line, which does have from-`|0…0⟩` prep).
- The **physically-aligned ideal state `φ`** (support-aligned with the actual welded state, realizing the
  ideal event mass, overlap-close to actual) is **never constructed** — it is a free parameter with
  `hIdealEq`/`hov` left undischarged (the documented "fork": `gidney25_A2_transfer_of_overlap`
  `EHWeldedAssumption2.lean:46`; `Gidney25A2SuccessTransferEHtau_of_physIdeal_additive`
  `EHWeldedA2Transfer.lean:231`). `EHEmbeddedIdealPlus`'s concrete witness is explicitly support-mismatched.

`EHWeldedA2Transfer` is a **genuine reduction** (not a restatement) down to `φ` + its overlap deficit — but
that residual **is** the un-closed core of the input-state gap.

---

## Layer P — Physical / QEC — **number-bookkeeping only** (content effectively absent)

There **is** a Gidney-2025 physical audit (`FormalRV/Audit/Gidney2025/`), but it is arithmetic tallies over
paper-stated literals, not verified QEC.

**Proven (axiom-clean, `decide`/`rfl` over Nat literals):**
- `gidney2025_physical_tally` (`SystemZones.lean:63`): cold `1280·430` + active-hot `131·1352` + idle-hot
  `7·18·1352` = `897864`; `gidney2025_slack` (`:80`): `897864 < 1_000_000` with `102136` slack — the <1M-qubit
  headline holds **as an arithmetic identity**.
- `gidney2025_hot_patch_size` (`L4_Code.lean:44`): `2·(25+1)² = 1352` (d=25 rotated surface-code patch size).
- `both_papers` (`System/Bounds/HardwareSensitivity.lean:134`): abstract magic-state spacetime floor / data-qubit
  counts for the Gidney2025 hardware record (units-caveated).

**Load-bearing stubs (why the content is effectively absent):**
- `QECCode.f_code` (subthreshold logical-error-rate ansatz) is an **identity stub** — no error suppression proven;
  `d=25` is a **recorded field**, never shown to achieve any logical error rate.
- `gidney2025_code` (`L4_Code.lean:28`) binds `hx:=[], hz:=[]` — **parity matrices stubbed**; no stabilizer
  schedule, no distance verification.
- **L3 PPM / lattice-surgery** realization of the CFS residue-arithmetic circuit is an explicit **GAP stub**
  (`L3_PPM.lean:1`). No distillation/cultivation (8T→CCZ) construction is wired to Gidney2025.
- The repo's real QEC infrastructure (surface codes, cultivation, LDPC) contains **zero** Gidney2025 references
  — it is wired to GE2021/CainXu.

The <1M-qubit claim is verified as a **tally of paper-stated component counts**, not as a zoned space-time
schedule derived from a compiled+error-corrected circuit.

---

## The stack, and where the seams are

```
 |0…0⟩ ──?PREP?──►  A2 superposition ──►  coherent oracle  ──►  IQFT/measure  ──►  dlog/factor recovery
     Layer A (ASSUMED:            Layer S (CLOSED:        Layer D (marginals   Layer D (recovery
     hand-written vector,         polynomial oracle =     PROVEN; success      DETERMINISTIC & proven;
     φ unconstructed)             EH SELECT, axioms=[])   ASSUMED via Assum.2) peak-law link UNBUILT)

 resource:  Layer R (OPEN — counts exist per-component & on a DIFFERENT (direct-modmult) skeleton;
                     no count on the bridged oracle; 6.5×10⁹ is a comment, not a theorem)
 physical:  Layer P (number tallies only; no code / distillation / surgery for this circuit)
```

**The three live seams, in leverage order:**
1. **Resource faithfulness (GAP 2)** — the paper's headline claim is a *resource* claim; the semantic oracle
   uses a different (direct-modmult) circuit than the paper's dlog loop1. Highest leverage.
2. **Input-state prep + physically-aligned `φ` (GAP 3 / Assumption 2)** — turn the hand-written A2 vector into a
   from-`|0…0⟩` prep and construct the overlap-close ideal state, discharging Assumption 2.
3. **Masked-QPE success + peak law (Layer D)** — connect the proven real Born marginals to the abstract Ekerå
   success witness via a discrete-log peak law on the actual welded circuit.

---

## Existing-doc reconciliation (and fixes applied)

The four prose audit docs are largely honest and paper-faithful on the conditional masked-QPE story, but the
audit flagged concrete defects, now corrected:
- **STALE (superseded by GAP-1 closure):** `COHERENT_ORACLE_TARGET.md` and `GIDNEY25_MODEXP_AUDIT.md`
  repeatedly said the "efficient coherent oracle … remains future work / is unbuilt." False since
  `ehCoherentModexpOracle2_seed_bridge`. → status-update banners point to this gap-map.
- **OVERCLAIM:** `PROOF_DEPENDENCIES.md` "quantum correctness of CFS Shor is FULLY CLOSED" / `PAPER_AUDIT.md`
  "quantum half PROVEN end-to-end" overstate a result that (by the docs' own admission) sidesteps the
  `ModMulImpl` residue-oracle→QPE encoding bridge by function-level composition, and does not close the
  Assumption-2-gated masked-QPE success. → corrected to "quantum half proven **modulo** the classical
  oracle-encoding bridge + Assumption 1/2."
- **Internal contradiction:** `GIDNEY25_MODEXP_AUDIT.md:482` "## NOT VERIFIED" banner immediately followed by
  "— VERIFIED" items — stale banner (the pure-state/Born-marginal items are verified; only the ≥1/8
  masked-QPE **success** remains conditional). → banner clarified.

---

## Overall verdict

**GAP 1 (semantic coherent oracle): CLOSED, axiom-clean (`[]`), unconditional.** This closes the single most
important structural inconsistency: the EH-Lemma / deviation / Born-marginal semantics now apply to a genuine
polynomial coherent circuit that provably reads `E = x + d·y`, not to an exponential SELECT stand-in.

**Everything above GAP 1 is honestly incomplete:** end-to-end **success** is `_under_Assumption2` (Layer D/A),
resource faithfulness (GAP 2, Layer R) is open and uses a different circuit than the paper's, and the
physical/QEC layer (P) is arithmetic bookkeeping over paper literals resting on stubs. The paper's headline
(<1M physical qubits, <1 week) is dominated by Layers R and P, which the semantic chain does not yet touch.

**Recommended next push (highest leverage): GAP 2** — build the paper's windowed dlog `loop1`, prove it equals
this oracle's value, and count it on the same object, targeting the ~6.5×10⁹ Toffoli figure as a theorem.
Alternatives: GAP 3 (from-`|0…0⟩` A2 prep + construct `φ`, discharging Assumption 2) or the Layer-D peak law.

*Generated 2026-07-12 from a grounded, adversarial per-layer `lean_verify` audit. Theorem axiom-status is as
returned by `lean_verify`; the GAP-1 bridge axiom set `[]` is the authoritative direct-verify value (an
audit sub-agent reported `{propext,Classical.choice,Quot.sound}` via an ASCII proxy owing to a Windows charmap
tooling bug — a tooling artifact, not a proof difference).*
