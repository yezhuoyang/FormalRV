# Gidney 2025 · auditing the cost of RSA-2048 factoring

[All three audits](../README.md) · [Resource results](Resource/README.md) · [Correctness argument](Semantic/README.md)

Craig Gidney’s [*How to factor 2048 bit RSA integers with less than a million noisy qubits*](https://arxiv.org/abs/2505.15917) combines residue arithmetic, measurement-based cleanup and yoked cold storage. The paper estimates **897,864 physical qubits and roughly 12 hours per shot**; its total factoring-time estimate is less than a week.

**Audit status, 2026-10-09:** the source-to-`.qppm` specification is proved under the paper’s explicit Assumption 2; the targeted Lean build of the current artifact (one record-parity grid per phaseup; every Toffoli through `|AutoCCZ>`) is green (5,400 jobs). The cold-storage program, compiled through the verified chain with the Lean-proved fan-out pass, has a VM-validated schedule of **15.39 days** with a peak-qubit bound of **1,054,214**, on the paper machine enlarged to **1,055,000 qubits** (re-recorded 2026-10-11 on the program repaired for soundness finding S2: the yoked code’s outer-check workspace charged, decodes streamed with a latency that grows with the job, the hot data blocks’ rounds without routes). With that workspace charged the maintained baseline (1,006,543) exceeds the paper’s million; without it the program fits the paper’s own machine (994,486 peak qubits, 18.86 days). This is an audit of that compiled schedule, not a lower bound on the paper’s algorithm. The semantic claim is under repair: the [soundness audit of 2026-10-10](../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md) found the paper-point theorems vacuous (S1, layout repaired) and Assumption 2’s gap apparently false at the paper point (S2, repair in progress).

```mermaid
flowchart LR
    A[Windowed residue arithmetic] --> B[Measurement and phase correction]
    B --> C[Hot / yoked cold storage]
    C --> D[Scheduled physical operations]
    D --> E[Independent resource VM]
```

## Arithmetic and storage optimizations

A lookup can write a table value into a temporary register, use it, and then erase it by measurement. Erasing the value is cheap only if the resulting phase is corrected. For an address superposition, a typical readout branch is

```math
\sum_x a_x |x,f(x)\rangle
\xrightarrow{X\text{-readout }r}
2^{-w/2}\sum_x a_x(-1)^{r\cdot f(x)}|x\rangle.
```

Applying the same sign again restores the address state. Our [coherent loop proof](Semantic/Loops/Loop1/Coherent/README.md) follows the records and this cancellation, while the physical compiler must realize the multi-target operations efficiently. Correct arithmetic alone would miss the phase; counting each target serially would miss the optimization.

## Gaps, assumptions and differences

The table separates **paper questions**, **our implementation choices**, and **unfinished validation**. Historical gaps are not automatically current defects.

| Kind | Finding and why it matters | Evidence / status |
|---|---|---|
| Paper assumption | Masked period finding’s Assumption 2 bounds the loss of useful outcomes. It is supported numerically in the paper and remains a hypothesis here. | [Success derivation](Semantic/README.md#what-the-success-bound-means) |
| Paper open task | Detailed cold-storage workload and streaming analysis is deferred. Moving exponent qubits between cold and hot codes needs syndrome extraction, decoding and a schedule. | [Faithfulness ledger, G-stream](Resource/Reports/FAITHFULNESS_LEDGER.md#g-stream-papers-own-open-item) |
| Paper/software discrepancy | Primitive scripts count a 6-bit lookup as 57 Toffolis; aggregate code counts 56. Addition similarly uses `n−1` versus `n−2`. Width conventions and the aggregate effect remain unresolved. | [Cost example below](#a-small-cost-cross-check) |
| Accounting, resolved | The VM counts 806,994,122 CCZ per shot, exactly the source program’s count. The paper’s 6.5·10⁹ is expected Toffolis per factoring over 9.2 shots, which is 709,068,218 per shot. The difference is our actual prime set (+4.0%), measured fix-ups charged as always taken instead of at their expected half (+8.9%), and one extra register bit plus the readout additions (+0.9%). In expectation the program is within 0.9% of the paper’s model. | [Ledger, 2026-10-08](Resource/Reports/FAITHFULNESS_LEDGER.md#findings-added-2026-10-08-toffoli-count-attributed-formalrv-cd) |
| Our layout | 511 hot blocks are retained because registers have separate ranges. Even with cold storage, data plus maintenance uses 1,070,545 qubits before additional workspace, exceeding the paper machine’s million. | [Gap attribution, section 3](Resource/Reports/GAP_ATTRIBUTION.md#3-physical-qubits) |
| Our schedule | Multi-target lookup, request-on-demand magic states and serialized work differ from the paper’s operation-level timing. Of the 57.17 days first validated, 20.3 were idle uniform steps in the power-product loops; the installed scheduler (`b95781ca`) telescopes them (39.64 days). Another 11.0 came from one masked phase-flip pass per output bit instead of one per phaseup; the program now runs one record-parity grid per phaseup, with its Lean proofs repaired, and validates at 28.42 days. Removing three more costs of ours (corrections by `|AutoCCZ>`, transversal port readouts, a peeled first adder trip) brought it to 19.21 days. None of these changes alters the Toffoli count. | [Gap attribution, section 2](Resource/Reports/GAP_ATTRIBUTION.md#2-runtime) |
| Model difference | Under our bandwidth and batching assumptions, oldest-syndrome completion is 20.6 µs hot / 319 µs cold. This does not directly establish the paper’s assumed uniform 10 µs reaction time. | [Machine derivation](Resource/Inputs/Paper/README.md) |
| Model difference | Hot rounds take 1,175 ns in the cold listing versus the paper’s 1 µs; hot patch accounting is 1,249 data/check qubits versus 1,352 including spacing. Factory costs use the latter convention. | [Machine differences](Resource/Inputs/Paper/README.md#known-differences-from-the-papers-machine-model-2026-10-07) |
| Model difference | The T-state service uses a weaker error target and one patch; the paper’s phase-gradient preparation uses four neighboring patches and a separate T supply. Factories are service contracts, not compiled internals. | [Machine inputs](Resource/Inputs/Paper/README.md) |
| Resolved: regeneration | The fused cold stage is now produced by the committed compiler (`d1b6545a`), and the fan-out pass is proved in Lean (`b1601828`, `3907f365`). The `.qec` was re-derived byte-identically at HEAD on 2026-10-08. The staged `.qec` → `.sysprog` scheduler still has no end-to-end Lean theorem. | [2M-qubit point](Resource/Inputs/Counterfactual_q2M/README.md) |
| Resolved: VM over-approximation | The VM closed each two-arm `case` guard (`1:` block, `0: skip`) into a frame, which raised the peak bound to 1,602,223 with an identical schedule. The rule that walks such an arm in place is installed (`9dabe3ba`, gated on the corpus, the test suite and targeted listings); fan8 and fan7 now both give 1,116,399. | [Ledger, 2026-10-08](Resource/Reports/FAITHFULNESS_LEDGER.md#findings-added-2026-10-08-toffoli-count-attributed-formalrv-cd) |
| Independent-check limit | The OCaml VM charges routes but does not independently require a completed route before every inter-patch two-qubit gate. That obligation still relies on compiler checks. | [Runtime study: cross-checks](Resource/Reports/RUNTIME_ATTRIBUTION.md) |
| Numeric guarantee on stated counts | The located-noise theorem needs schedule-aligned logical and idle location counts, which are not instantiated. The stochastic bound is proved at the `.qppm` layer and stated on its printed counts, with the idle locations of the System row's 6.75 days (stated inputs, the 20,980-prime instance of 2026-11-02, the machine of the seven-audit standard): `g25_budget` gives Λ ≤ 1.0397, and a run is a useful sample of the paper's multi-run recovery with probability at least 0.3270 (`PaperPointMultiRun.paper_point_success_fault`, `g25_value_useful`): nine useful samples in at most 27.53 expected runs (`paper_point_expected_runs_fault`). The good-pair event's 0.0441 (`g25_value`) was the shot count until 2 November 2026. | [Compiled specification](Semantic/Compilation/README.md) |
| Specification coverage | Two unused library helpers have no source specification; most compiled gadget-row results still have a full-strength source-row premise. The top-program theorem has its own completed composition. | [Exact theorem scope](Semantic/Compilation/README.md) |

**Resolved on our side:** yoked storage is now expressible; earlier all-hot capacity failures were our modeling limitation. The missing ANF vent and strict-comparison boundary were transcription repairs, not established paper bugs. Staged capacity checking now includes background measurement qubits. Older routing refusals included VM over-counts. The [ledger](Resource/Reports/FAITHFULNESS_LEDGER.md) and [September closure record](../../../docs/maintenance/GIDNEY2025_CLOSURE_2026-09-30.md) preserve the history.

## A small cost cross-check

The paper’s primitive lookup construction splits six address bits into two groups of three. Power products cost 8 ANDs and their cross terms cost 49 multi-target Toffolis: **57** total. The aggregate reference formula instead gives **56**:

```python
address_bits = 6
entries = 1 << address_bits
primitive_count = entries - address_bits - 1        # 57
aggregate_count = entries - entries.bit_length() - 1  # 56
print(primitive_count, aggregate_count)
```

These are the formulas in `facto/operations/lookup/main1_print_lookup_cost_table.py` and `facto/algorithm/prep/_execution_config.py` in the [official archive](https://zenodo.org/records/15347487). The [historical investigation](Semantic/Reports/LOOP1_PAPER_FAITHFUL_GAP.md) records this discrepancy; its old semantic-completion claims are superseded by the later proof chain.

## Reproduce or inspect

Run from the repository root with the [project prerequisites](../../../README.md):

```sh
lake build FormalRV.Targets.Gidney2025
```

The default `lake build` checks the core, so use this explicit paper target. It includes RSA-2048 certificate checking and can be substantial.

For physical resources, follow the [current point](Resource/Inputs/Counterfactual_q1054k_guard_windows/README.md): it lists the inputs, md5s and commands that regenerate the cold `.qec` and the listing and rerun the VM. The [stream point](Resource/Inputs/Counterfactual_q1051k_stream/README.md) (16.11 days on 1,051,000 qubits, those rounds routed) and the [batch-decode point](Resource/Inputs/Counterfactual_q1051k_ws/README.md) (19.05 days) precede it. The [paper-machine point](Resource/Inputs/PaperMachine_q1M/README.md) (18.86 days at 1,000,000 qubits, the yoked workspace not charged), the [AutoCCZ point](Resource/Inputs/Counterfactual_q1500k_accx/README.md) (19.21 days on 1.5 million qubits), the [record-parity point](Resource/Inputs/Counterfactual_q1500k_parity/README.md) (28.42 days, plain `|CCZ>` states), the [S-CCX point](Resource/Inputs/Counterfactual_q1500k_sccx/README.md) (39.64 days, before the phaseup rewrite), the [fan8 point](Resource/Inputs/Counterfactual_q2M/README.md) (the same schedule from the pre-switch `.qppm`), the provisional [1.5M-qubit fan7 replay](Resource/Inputs/Counterfactual_q1500k/README.md) and the older [3M-qubit experiment](Resource/Inputs/Counterfactual_q3M_cdb/README.md) are retained as superseded evidence.

Program stages here are folders. Read their joined text through `scripts/program_sources.py`; individual members are not standalone programs. The root holds the source, the `.qppm`, the verified chain’s hot `.qec` and the audited listing `Gidney2025.sysprog/` (md5 `2bc9b096`, 6.750 days on 1,054,000 qubits at the 20,980-prime instance of 2026-11-02 on the machine of the seven-audit standard, the System row of the runtime hierarchy; [machine and verdict](Resource/Inputs/Standard/README.md); 6.785 days, md5 `bd062f26`, on the strict point's machine before the standard; owner decisions 2026-10-20, 2026-11-02 and 2026-11-10). The listing is not compiled from the root `.qec`: it is compiled, with derived contracts, from the cold `.qec` of the [strict point](Resource/Inputs/Strict_q1054k_shares/README.md), lowered from the root `.qppm`; that folder holds its recipe and the machine before the standard. The memory-tails listing that was here (6.65 days, md5 `435ce8a5`, from the `.qppm` before `S-ACCX-OPEN`) is kept with its own point, [`Counterfactual_q1054k_guard_windows`](Resource/Inputs/Counterfactual_q1054k_guard_windows/README.md); its recipe is refused by the compiler since `14263282`, which charges the yoked rounds' classical data.
