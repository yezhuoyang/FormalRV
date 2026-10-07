# Gidney 2025 · auditing the cost of RSA-2048 factoring

[All three audits](../README.md) · [Resource results](Resource/README.md) · [Correctness argument](Semantic/README.md)

Craig Gidney’s [*How to factor 2048 bit RSA integers with less than a million noisy qubits*](https://arxiv.org/abs/2505.15917) combines residue arithmetic, measurement-based cleanup and yoked cold storage. The paper estimates **897,864 physical qubits and roughly 12 hours per shot**; its total factoring-time estimate is less than a week.

**Audit status, 2026-10-07:** the source-to-`.qppm` specification is proved under the paper’s explicit Assumption 2. A separate, provisional cold-storage schedule has a saved VM upper bound of **57.17 days and 1,324,152 peak qubits**, on a machine enlarged to **1.5 million qubits**. This is an audit of that compiled schedule, not a lower bound on the paper’s algorithm.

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
| Our layout | 511 hot blocks are retained because registers have separate ranges. Even with cold storage, data plus maintenance uses 1,070,545 qubits before additional workspace, exceeding the paper machine’s million. | [Resource explanation](Resource/README.md#why-the-paper-machine-refuses-our-layout) |
| Our schedule | Multi-target lookup, request-on-demand magic states and serialized work differ from the paper’s operation-level timing. The 57.17-day excess is not yet attributed item by item. | [Dated runtime study](Resource/Reports/RUNTIME_ATTRIBUTION.md) |
| Model difference | Under our bandwidth and batching assumptions, oldest-syndrome completion is 20.6 µs hot / 319 µs cold. This does not directly establish the paper’s assumed uniform 10 µs reaction time. | [Machine derivation](Resource/Inputs/Paper/README.md) |
| Model difference | Hot rounds take 1,175 ns in the cold listing versus the paper’s 1 µs; hot patch accounting is 1,249 data/check qubits versus 1,352 including spacing. Factory costs use the latter convention. | [Machine differences](Resource/Inputs/Paper/README.md#known-differences-from-the-papers-machine-model-2026-10-07) |
| Model difference | The T-state service uses a weaker error target and one patch; the paper’s phase-gradient preparation uses four neighboring patches and a separate T supply. Factories are service contracts, not compiled internals. | [Machine inputs](Resource/Inputs/Paper/README.md) |
| Missing proof / regeneration | The stored fused cold stage came from an uncommitted pass. Its empty-selection case and link into the main soundness induction were open when this run was recorded. | [Provisional run and pinned replay](Resource/Inputs/Counterfactual_q1500k/README.md) |
| VM validation gap | The saved `a10cb1c0` run predates later case-arm timing and record-causality findings. Matching case shapes occur in all three papers; the Gidney2025 result needs revalidation after the fixes. | [Cross-paper VM findings](../GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md#1-summary) |
| Independent-check limit | The OCaml VM charges routes but does not independently require a completed route before every inter-patch two-qubit gate. That obligation still relies on compiler checks. | [Runtime study: cross-checks](Resource/Reports/RUNTIME_ATTRIBUTION.md) |
| Missing numeric guarantee | The located-noise theorem needs schedule-aligned logical and idle location counts. A nonvacuous numeric success bound has not been instantiated for this provisional physical run. | [Compiled specification](Semantic/Compilation/README.md) |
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

For physical resources, follow the [pinned 1.5M-qubit replay](Resource/Inputs/Counterfactual_q1500k/README.md). It reproduces the historical VM verdict for the stored listing; it cannot regenerate the provisional fused `.qec` from the committed compiler. The older [3M-qubit experiment](Resource/Inputs/Counterfactual_q3M_cdb/README.md) predates VM soundness fixes and is retained as historical evidence.

Program stages here are folders. Read their joined text through `scripts/program_sources.py`; individual members are not standalone programs. The root’s older hot `.sysprog` is not the cold counterfactual whose result is quoted above.
