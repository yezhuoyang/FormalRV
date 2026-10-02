# Audit · gidney-ekera-2021 — 20M qubits, ~8 h (arXiv:1905.09749)

**Headline claim:** RSA-2048 in ~20,000,000 physical qubits, in ~8 hours.

Rigorous structure (semantic first, resource next); [`Verifier.lean`](Infra/Verifier.lean) runs
`#verify_clean` on the ✅ theorems (a `sorry`/native axiom would fail the build). The 8 h / 20 M are
demonstrated as **feasible ceilings** under the paper's own parameters — not asserted.

## Contract composition of the parsed `.prog` (2026-09-07)

[`HoareContractChain.lean`](../Contracts/HoareContractChain.lean) proves the parsed `ge2021Ideal` row
(`ensures`, `Pr ≥ 1/16`, `ValidState`) from the parsed, guarded rows of `gModExpIdealLoaded`
and of the coherent `gIdealIQFT` (strengthened in [`GE2021.shared.prog`](../../GE2021.shared.prog)
to a `∀α` row with spectator slices), with both rows' `requires` derived from the top
`requires` ([`HoareModExpRequires.lean`](../ModExp/HoareModExpRequires.lean),
[`HoareIQFTRequires.lean`](../Readout/Fourier/HoareIQFTRequires.lean)). Statements 1–4 and 7–8 still enter
through their lowerings; the reasons and the remaining gaps are in the 2026-09-07 section of
[`../../../DesignReview_2026_09_04/SemanticContinuation_2026_09_06.md`](../../../DesignReview_2026_09_04/SemanticContinuation_2026_09_06.md).
⚠ `GE2021.qppm` still carries the old basis IQFT row until it is regenerated.

## The verified headlines (2026-07 tier — START HERE)

Every theorem below is re-gated on every build in
[`FormalRV/Audit/HEADLINES.lean`](../HEADLINES.lean) (`#verify_clean`: complete proof, axioms ⊆
`{propext, Classical.choice, Quot.sound}`). The **authoritative** assumption/gap ledger is
[`GE2021_FAITHFULNESS_GAP_MAP.md`](GE2021_FAITHFULNESS_GAP_MAP.md) (2026-07-22, per-layer verdicts
vs the paper's own `estimate_costs.py`) together with
[`SESSION_HANDOFF_2026-07-22.md`](SESSION_HANDOFF_2026-07-22.md); on any conflict with the older
prose below (which documents the June-era ARITHMETIC/resource tier), those two files win.

| Tier | Theorem (build-gated) | File | Claim | Residual hypotheses |
|---|---|---|---|---|
| **1 — factors at paper count** | `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count` | [`Oracle/MeasuredPC/EHMeasuredUnaryPCSCFused.lean`](Oracle/MeasuredPC/EHMeasuredUnaryPCSCFused.lean) | the fused semi-classical measured-unary oracle FACTORS, at the paper-count Toffoli | `EHNoWrap` + mechanical side-conditions |
| **2 — from-\|0…0⟩ end-to-end** | `ge2021_from_zero_end_to_end` | [`Capstone/GE2021FromZeroEndToEnd.lean`](Capstone/GE2021FromZeroEndToEnd.lean) | literal from-\|0…0⟩ circuit: quantum success + s-run + E(shots) + recovery + RSA factoring | `EHNoWrap` (sole analytic gap, = paper Assumption 1), `hregime`, `hcm`, RSA factor structure, abstract `P_deviant` (M3-scoped), mechanical — the exact list is the ★★ block at [`Capstone/GE2021FromZeroEndToEnd.lean`](Capstone/GE2021FromZeroEndToEnd.lean) lines 45–73 |
| **3 — measured density** | `ehMul_from_zero_measured_density_success_BennettRev` | [`Oracle/GrayBennett/EHGrayBennettMeasuredDensity.lean`](Oracle/GrayBennett/EHGrayBennettMeasuredDensity.lean) | measured-DENSITY success ≥ 1/8 − ε on the literal measured Bennett pipeline at the count-optimal oracle | `EHNoWrap` + side-conditions |
| **4 — physical resource circuit** | `ge2021_realCircuit_multiRun_separating_end_to_end_phys` | [`Deviation/Resource/EHResourceRealCircuitPhys.lean`](Deviation/Resource/EHResourceRealCircuitPhys.lean) | the literal physical from-\|0…0⟩ RESOURCE circuit: multi-run separating success end-to-end | `EHNoWrap`, `hregime`, `hcm`, mechanical |
| **resource weld** | `ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound` | [`Modexp/AtMul/ModExpAtSameObjectWeld.lean`](Modexp/AtMul/ModExpAtSameObjectWeld.lean) | same-object weld: on ONE gate, oracle correctness AND Toffoli count AND Shor bound | resource anchor (see the note below) |

> **The verified resource result (read this).** The Toffoli-count statement the audit stands behind
> is the **same-object weld** `ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound`:
> for ONE syntactic gate `G` (the measured windowed modular multiplier), it proves —*on the identical
> gate*— (1) oracle correctness `G(x) = (a^(2^i)·x) mod N`, (2) the Toffoli count
> `2·numWin·(4w·2^w + 8bits)`, and (3) the Shor bound `≥ κ/(log₂N)⁴`. A resource number is attached
> only to a gate whose semantics **and** success are proven.
>
> The paper's headline **`2.58×10⁹` / `2.7×10⁹` Toffoli figures are an *un-welded paper-reproduction*:**
> they are the count of the *stacked* `modExpAt` term, whose only proven value is one inner
> multiply-add block's coset value — they are **not** welded to the full-modexp value (proven on a
> *different*, reused-register object) nor to the success bound. They reproduce the paper's accounting
> (checked internally consistent), but are **not** a count on the verified oracle. Do not read them as
> such.

## Settings a reader should check match the paper
- distance d = 27; per-logical tile 2·(d+1)² = 1568; logical qubits = 6200 (Ekerå–Håstad windowed)
- total budget 20,000,000 (Computation 9.72 M + Factory 10.28 M); cycle 1 µs; Toffoli count 2.7×10⁹

## Per-layer ledger  (✅ verify-clean · ➗ arithmetic-only · ⬜ recorded/GAP)

| Layer | File | Status |
|---|---|---|
| Hardware | [`Hardware.lean`](Infra/Hardware.lean) | recorded (1e-3, 1 µs) |
| System zones | [`SystemZones.lean`](Infra/SystemZones.lean) | ✅ zones partition 20 M; ✅ schedule fits + over-budget REJECTED; ✅ decoder is a real constraint |
| L1 algorithm | [`L1_Algorithm.lean`](Infra/L1_Algorithm.lean) | ✅ shared N-parametric success bound |
| L2 arithmetic | [`L2_Arithmetic.lean`](Infra/L2_Arithmetic.lean) | ✅ shared verified Cuccaro adder |
| L3 PPM | [`L3_PPM.lean`](Infra/L3_PPM.lean) | ✅ shared verified surface-code surgery (one logical PPM) |
| L4 code | [`L4_Code.lean`](Infra/L4_Code.lean) | ⬜ recorded rotated surface code d=27 (parity matrices not constructed) |
| Verifier | [`Verifier.lean`](Infra/Verifier.lean) | ➗ **arithmetic-only** numeric ceiling (axiom-free `decide`): `gidney_ekera_2021_reproduced` checks 19.44 M ≤ 20 M and 8 h ≤ the time ceiling — a NUMERIC reproduction of the paper's tally, NOT a semantic device-correctness proof. The ✅ SEMANTIC content (realized circuit = paper formula by theorem, value witnesses) is in `WorkloadAssembly.lean` (next row). |
| Workload assembly | [`WorkloadAssembly.lean`](Infra/WorkloadAssembly.lean) | ✅ literal = paper formula = realized circuit, BY THEOREM (axiom-free): `2,622,824,448` = `WindowedCostModel.toffoliCount 2048 3072 11`; circuit `modExpAt` realizes `2,578,993,152` with the gap exactly `43,831,296` = +1 rounding + runway folding; `n_toff = 2.7×10⁹` is a sound ceiling on all three; per-lookup row `5205 + 1 = 5206`; value-semantics witness. ✅ **§5–§7 (this session):** qubit width `6162` verified circuit `+27` = paper `6189` (`audit_qubit_count_realized_by_circuit`); modexp value `a^e mod N` on TRUE N (`audit_modexp_value_witness`); optimal-count multiplier mod-N correct in coset rep under no-wrap (`audit_optimal_count_is_modN_correct`), residual = probabilistic `CosetDeviationBound`. Honest-gap ledger |
| Codegen | [`Codegen.lean`](Infra/Codegen.lean) | emits the ACTUAL construction at each level via the general emitters (small reps; GE2021 params noted in comments) |

## Our approach
A finite zoned architecture machine-checks the reported 20 M as a real budget (over-budget schedules
are rejected); a verified surface-code area/time law (proven `∀ model`) reproduces the headline:
qubits 19.44 M = 6200 · 2·1568 ≤ 20 M, time ceiling ~20.25 h (naive sequential). The reproduction
`gidney_ekera_2021_reproduced` is **axiom-free but arithmetic-only** — a `decide` numeric ceiling over
the area/time formulas, NOT a semantic device proof; the semantic realization (circuit = formula by
theorem) lives in `WorkloadAssembly.lean`.

## Where each headline number comes from TODAY (honest sourcing)

| Number | Lives at | Status |
|---|---|---|
| **20,000,000 qubits** | `ge2021_reported_qubits` (`System/NaiveUpperBound.lean`) | paper LITERAL; checked against the **verified area formula** `ge2021_naive.qubits = 19,443,200 = 6200·(2·1568) ≤ 20 M` (`ge2021_qubits_derived`, `ge2021_qubits_reproduce_reported`, [`Verifier.lean`](Infra/Verifier.lean)) |
| **8 hours** | `ge2021_reported_time_us_tenths = 288×10⁹` tenths-µs (`System/NaiveUpperBound.lean`) | paper LITERAL; shown 2–3× UNDER the **verified** naive-sequential ceiling `2.7×10⁹ · 27 · 1 µs ≈ 20.25 h` (`ge2021_time_ceiling`, `ge2021_time_gap_2_to_3x`) — the factor is pipelining, the GAP below |
| **Verified resource (the result we stand behind)** | `ModExpAtSameObjectWeld.ge2021_oracle_correct_AND_counted_AND_bound` | ✅ **SAME-OBJECT WELD**: for ONE gate `G = measWindowedModNEncodeGate` (the measured windowed mod-multiplier), all three on the IDENTICAL term — (1) oracle correctness `G(x)=(a^(2^i)·x) mod N`, (2) Toffoli count `2·numWin·(4w·2^w+8bits)`, (3) Shor bound `≥ κ/(log₂N)⁴`. The count rides a gate whose semantics **and** success are proven |
| **2.58×10⁹ / 2.7×10⁹ Toffolis** | `ge2021_work.n_toff`; `WorkloadAssembly.audit_toffoli_realized_by_circuit` | ⚠️ **UN-WELDED PAPER-REPRODUCTION FIGURE** (NOT a count on the verified oracle). The paper's cost **FORMULA** is verified exactly (`503808·5206 = 2,622,824,448`, `WindowedCostModel.toffoliCount_rsa2048`) and the *stacked* `modExpAt` **CIRCUIT** has count `2,578,993,152` (residual `+1 rounding + runway folding = 1.67%`). HONEST SCOPE: this number is on the STACKED `modExpAt`, whose **only** proven value is one INNER multiply-add block's coset value (`ShorComposed.countOptimal_value_and_count_rsa2048`). The full modexp value `a^e mod N` is proven on a **DIFFERENT** (reused-register) object (`WindowedModExpValue.windowedModNExp_value`), and the success bound rides **yet another** gate. So `2.58×10⁹` reproduces the paper's accounting but is **not** welded to verified oracle semantics — use the SAME-OBJECT WELD row above for the verified resource |
| **6200 logical qubits** | `ge2021_work.n_logical` / `SystemZones.ge2021_logical_qubits` | paper LITERAL (Tab. 1, Ekerå–Håstad windowed); now reconciled to a **VERIFIED circuit width** (`WorkloadAssembly.audit_qubit_count_realized_by_circuit`, axiom-free): the literal `6200 = paperWidthFigure 2048 11 (= 6189) + 11` (abstract rounding), and the reused-register windowed-modexp circuit width read off the `Gate`-IR is `6162`, with `6162 + 27 = 6189` — the `+27` is the named coset/runway padding delta (`WindowedWidthAudit.verified_vs_paper_rsa2048`, `verified_width_rsa2048`) |
| **9,633,792 data qubits** | `MagicScheduleComplete.rsa2048_data_qubits` | reconciled to the SystemZones derivation `3n × 2(d+1)²` at d=27 (`WorkloadAssembly.audit_data_qubit_literal_eq_derived`, axiom-free) |
| **d = 27, tile 2(d+1)² = 1568** | `ge2021_code` ([`L4_Code.lean`](Infra/L4_Code.lean)) | paper formula RECORDED; the distance-27 code itself is a real verified construction `[[1405, 1, 27]]` (`ge2021_distance_is_verified_code`, [`Verifier.lean`](Infra/Verifier.lean)), but the rotated-patch parity matrices are not constructed (L4 GAP) |

> **Landed:** [`WorkloadAssembly.lean`](Infra/WorkloadAssembly.lean) equates literal =
> formula = circuit count **by theorem** (all `#verify_clean`-gated):
> `audit_toffoli_literal_eq_cost_model` (Verifier literal = `WindowedCostModel`
> formula), `audit_magic_budget_eq` + `audit_data_qubit_literal_eq_derived`
> (system literals reconcile), `audit_toffoli_realized_by_circuit` (the
> value-correct `modExpAt` realizes `2,578,993,152`; gap exactly `43,831,296 =
> 503808·1 + 503808·86` = lookup rounding + runway folding),
> `audit_n_toff_upper_bounds_circuit` (`2.7×10⁹` dominates circuit, literal, and
> formula), `audit_per_lookup_add` (circuit `5205 + 1 =` paper `5206`),
> `audit_value_semantics_witness` (the counted lookup-add computes
> `acc += T[addr] mod 2^bits`). **This session added three rows** (all
> `#verify_clean`-gated): `audit_qubit_count_realized_by_circuit` (§5 — the
> `6200`/`6189` qubit headline reconciled to the VERIFIED reused-register circuit
> width `6162`, delta `+27` = named coset padding),
> `audit_modexp_value_witness` (§6 — the COUNTED windowed modexp computes
> `a^e mod N` on the TRUE modulus, classical exponent), and
> `audit_optimal_count_is_modN_correct` (§7 — the optimal-count mod-`2^bits`
> multiplier is mod-N correct in the coset rep, EXACT under no-wrap; the single
> residual is the probabilistic `CosetDeviationBound`). Plus an HONEST-GAP LEDGER
> for what still has no verified circuit (coset-wrap deviation = the one named
> arithmetic obligation; runway-fold `Gate`; Ekerå–Håstad PE; pipelining ≈2.5×;
> whole-circuit STACKED width; the modexp-in-QPE weld).

## Import map for auditors — paper claim → which module to import

Master copy: the **auditor's routing table** in
[`FormalRV/Arithmetic/Windowed/README.md`](../../../../Arithmetic/Windowed/README.md)
(per-claim file + headline theorem). The GE2021-relevant rows:

| GE2021 claim | Import | Headline |
|---|---|---|
| Windowed multiply, value + per-window count (any adder, any `w`) | `FormalRV.Arithmetic.Windowed.WindowedCircuitCorrect` | `windowedMulCircuitOf_correct`, `tcount_windowedMulCircuitOf` |
| Babbush QROM read, Gray-code `2·(2^w−1)` Toffolis (the lookup term) | `FormalRV.Arithmetic.UnaryLookup.UnaryLookupGrayCode` | `grayLookupReadAt_selects_word`, exact gap `tcount_lookupReadAt_eq_w_mul_gray` |
| Measurement-based uncompute (1905.07682 App. C; the residual ×2) | `FormalRV.Shor.MeasuredLookupUncompute` / `MeasuredANDUncompute` / `PhaseLookupFixup`; value-correct measured lookup-add: `FormalRV.Shor.MeasUncomputeAt` | `measWordUncompute_perfect`, `babbushLookupAddAtValueSpecOn_holds` |
| The cheap `2^{w/2}` fixup | `FormalRV.Shor.SplitPhaseFixup` | `measWordUncompute_splitPhaseLookup` |
| Paper's exact ℚ cost formulas (l.712; `0.3 n³`) | `FormalRV.Arithmetic.Windowed.WindowedCostModel` | `toffoliCount_rsa2048`, `toffoliCount_le_paper` |
| Circuit-total ↔ paper-total bridge (gap exactly named) | `FormalRV.Shor.WindowedComposedCost` (structure: `FormalRV.Shor.WindowedComposed`) | `total_gap`, `rsa2048_head_to_head` |
| Cuccaro adder (l.593, `2n` per add) | `FormalRV.Arithmetic.Cuccaro.CuccaroFull` | `cuccaro_n_bit_adder_full_correct` |
| Exactly-modular windowed multiply (per-window mod N) | `FormalRV.Arithmetic.Windowed.WindowedModN` | `windowedModNMulCircuit_correct` |
| Windowed modexp VALUE `a^e mod N` (TRUE N, classical exponent) | `FormalRV.Shor.WindowedModExpValue` | `windowedModNExp_value`, `windowedModNExpInPlace_correct` |
| Verified reused-register windowed-modexp logical-qubit WIDTH (6162 @ RSA-2048) | `FormalRV.Shor.WindowedWidthAudit` | `verified_width_rsa2048`, `verified_vs_paper_rsa2048` |
| Coset bridge: optimal-count mod-`2^bits` multiplier is mod-N correct (coset rep, no-wrap) | `FormalRV.Arithmetic.Windowed.WindowedCoset` | `windowedCosetMul_correct` |
| Coset wrap deviation REDUCED: finite union-bound `=` `totalDeviation` at runway advance | `FormalRV.Arithmetic.Windowed.WindowedCosetDeviation` | `audit_coset_deviation_reduced` (`wrapProbCount_le_countingBoundQ` + `countingBound_eq_totalDeviation`) |
| Order-finding success bound (L1) | `FormalRV.Shor.StandardShor` | `orderFindingSucceeds` |
| 20 M budget as a finite zoned machine; schedule fits; over-budget rejected | [`SystemZones.lean`](Infra/SystemZones.lean) (this folder) | see ledger above |
| The capstone reproduction | [`Verifier.lean`](Infra/Verifier.lean) (this folder) | `gidney_ekera_2021_reproduced` (axiom-free) |

## GAP we determined / STILL UNSOLVED

> **Above-arithmetic gaps remain (EH phase estimation + pipelining); the one
> remaining ARITHMETIC obligation is now isolated to the coset-wrap deviation.**

- **the coset-wrap deviation = the ONE remaining arithmetic obligation, now
  REDUCED (not closed).** The optimal-count mod-`2^bits` windowed multiplier is
  mod-N correct in the coset representation EXACTLY under the deterministic no-wrap
  hypothesis (`audit_optimal_count_is_modN_correct` → `WindowedCoset.windowedCosetMul_correct`).
  The wrap bound itself is no longer bare measure theory: `WindowedCosetDeviation`
  PROVES (kernel-clean) the finite union-bound count fraction
  `card(badOffsets)/window ≤ numAdds·adv/window` (`wrapProbCount_le_countingBoundQ`,
  via the deterministic `noWrap_chain_bound`) AND the EXACT ℚ identity
  `countingBoundQ` at the runway advance `Δ = n/g_sep` `=` `totalDeviation`
  (`countingBound_eq_totalDeviation`), giving RSA-2048 `41/536870912 ≈ 7.64×10⁻⁸ ≤ 10⁻⁷`
  (`audit_coset_deviation_reduced`). **Sub-gap (1) is now CLOSED (2026-06-27): the
  runway `Gate` IS built.** The per-add advance `Δ = n/g_sep` is no longer a carried
  hypothesis — the oblivious-carry-**runway** adder `runwayAddK`
  (`FormalRV/Arithmetic/ObliviousRunwayAdder/`) is constructed and VERIFIED, and
  `RunwayAdderAdvance.runwayAddK_advance_genuine` PROVES the real runway occupancy of
  the gate is `≤ k = n/g_sep`. `CosetDeviationCircuitTied.ge2021_coset_deviation_circuit_tied`
  (`#verify_clean`) wires this into the audit: the RSA-2048 `wrapProb` EQUALS the
  CIRCUIT-TIED `totalWrapFracD` (per-add numerator = the real
  `kRunwayOccupancy (applyNat (runwayAddK 1024 k) f)`), `≤ 10⁻⁷`. So the earlier
  "verified PLAIN coset multiplier advances by `≤ N`, would need `g_pad ≈ n`" limitation
  is superseded by the runway truncation `Δ = n/g_sep`, now circuit-proven. **What
  honestly REMAINS:** (2) the finite fraction is TAKEN AS the probability (counting
  interpretation; no measure space constructed) — `card`-monotonicity, not a measure.
  (Note: the stale `WindowedCoset.ObliviousCarryRunway` *placeholder structure* — which
  demanded a runway circuit equal to the MONOLITHIC `windowedMulCircuit` via `decodeAccOf`
  — was DELETED 2026-06-27; the real runway gadget is the SEGMENTED `runwayAddK`/
  `runwayWindowedMul` (`contiguousDecode`), which is what Gidney actually uses and is
  verified.) An OPTIONAL enhancement (not an audit hole — the EXACT multiplier already
  rides the full Shor bound) is the runway-on-full-Shor-bound lift (`RunwayWindowed`
  M8–M12: eigenstate→QPE→coset bound, needs the in-place runway swap + the
  contiguous↔linear decode bridge). The `+86`/lookup runway share and the `+27`
  qubit-width coset padding are the SAME `g_pad`/`g_sep` accounting;
- the ~2.5× TIME gap (8 h vs the 20.25 h sequential ceiling) = **reaction-limited pipelining** of the
  2.7×10⁹-Toffoli critical path — the schedule layer permits it, the paper claims it, but full
  RSA-scale pipelining is not verified (ABOVE-arithmetic);
- the **Ekerå–Håstad**-specific phase estimation / post-processing is not formalized — L1 uses the
  shared N-parametric order-finding success bound with the EH window count (`q_A = 3072`) as input
  (ABOVE-arithmetic);
- the qubit WIDTH is now a verified circuit count (`audit_qubit_count_realized_by_circuit`: reused-register
  `6162`, `+27` named coset padding = paper `6189`); the residual `~3%` (≤600 k physical) is the
  magic factory's detailed wiring (arithmetic-verified as a formula, layout not spelled out), and the
  STACKED-region whole-circuit `modExpAt` width theorem (`width_modExpAt_le`) is still deferred;
- the L4 surface-code parity matrices are not constructed (standard code, recorded tuple); end-to-end
  Hilbert-space closure is delimited per the source headers.

## Program artifacts

`GE2021.prog` is the logical program. `GE2021.shared.prog` holds its shared gadgets. `GE2021.readout_resource.prog` uses those same gadgets and adds the already-proved readout qubit-budget clause; it replaces the formerly draft-named contract input without changing its contents or proof obligations. The old distance-3 `.qec`/`.sysprog` snapshots and provisional machine inputs have been removed. Actual distance-27 compilation inputs are under `../SystemPaperInputs/GE2021`.
