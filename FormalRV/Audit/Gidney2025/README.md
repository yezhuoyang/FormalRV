# Gidney 2025 · auditing the cost of RSA-2048 factoring

[All paper audits](../README.md) · [Resource results](Resource/README.md) · [Correctness argument](Semantic/README.md)

Craig Gidney’s [*How to factor 2048 bit RSA integers with less than a million noisy qubits*](https://arxiv.org/abs/2505.15917) combines residue arithmetic, measurement-based cleanup and yoked cold storage. The paper estimates **897,864 physical qubits and roughly 12 hours per shot**; its total factoring-time estimate is less than a week.

**Audit status.** The program meets its written specification, and so does the compiled `.qppm`: both are proved in Lean under the paper’s own Assumption 2, which the paper supports numerically and does not prove. The compiled schedule takes **6.750 days** a run and at most **1,053,667 qubits**, validated by the independent VM in strict mode on a machine of 1,054,000 qubits. With the expected number of runs the bound for one factorization is **185.7 days**, against the paper’s 4.96. This is the cost of one complete compiled program, not a lower bound on the paper’s algorithm. The [faithfulness ledger](Resource/Reports/FAITHFULNESS_LEDGER.md) compares every assumption with the paper.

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

The [faithfulness ledger](Resource/Reports/FAITHFULNESS_LEDGER.md#gaps-by-source) lists every gap by its source. The main ones:

| Kind | Finding and why it matters | Evidence |
|---|---|---|
| Paper’s assumption | Assumption 2 of masked period finding bounds the loss of useful outcomes. It is supported numerically in the paper and is a named hypothesis here. | [Success derivation](Semantic/README.md#what-the-success-bound-means) |
| Left open by the paper | Moving exponent qubits between cold and hot codes needs syndrome extraction, decoding and a schedule. The paper leaves that workload to future work; the compiled program has one. | [Ledger](Resource/Reports/FAITHFULNESS_LEDGER.md#left-open-or-not-priced-by-the-paper) |
| Not priced by the paper | Routing has an area and no bandwidth, and one 10 µs reaction time stands for every decode. In the compiled program routing is the service closest to its limit, and 1,486 decoders are reserved. | [Ledger](Resource/Reports/FAITHFULNESS_LEDGER.md#machine), [machine derivation](Resource/Inputs/Paper/README.md) |
| Stated, hard to realize | One Toffoli every 25 µs. A compiled adder cell takes 437 µs, a lookup 35 ms and an addition 20 ms, against at most 2 ms each. | [Ledger](Resource/Reports/FAITHFULNESS_LEDGER.md#where-the-time-goes), [gap attribution](Resource/Reports/GAP_ATTRIBUTION.md#2-runtime) |
| Not in the compiled program | Registers keep their blocks for the whole run: 415 hot blocks against the paper’s 131 patches. They are the whole excess in qubits. | [Ledger](Resource/Reports/FAITHFULNESS_LEDGER.md#where-the-qubits-go) |
| Paper and its software | The primitive scripts count a 6-bit lookup as 57 Toffolis, the aggregate code as 56, and an addition as `n−1` or `n−2`. | [Example below](#a-small-cost-cross-check) |
| Accounting | 782,383,382 Toffolis a run against the paper’s 709,068,218: 0.8% from the number of primes, 8.6% from corrections reserved as always taken, 0.9% from one more register bit. In expectation the program is within 0.9% of the paper’s model. | [Toffoli count](Resource/Reports/FAITHFULNESS_LEDGER.md#toffoli-count) |
| Limit of the VM | It charges routes and does not require a completed route before every two-qubit gate between patches; the compiler checks that. | [Verdict](Resource/Inputs/Standard/vm.json), `gate_without_route` |
| Numeric guarantee | At the paper’s rates, over the `.qppm`’s printed counts and the idle locations of 6.75 days, the fault budget is Λ ≤ 1.0397 (`g25_budget`). A run is a useful sample of the paper’s multi-run recovery with probability at least 0.3270 (`g25_value_useful`), and nine useful samples take at most 27.53 expected runs (`paper_point_expected_runs_fault`). | [Compiled specification](Semantic/Compilation/README.md) |
| Specification coverage | Two unused library helpers have no source specification, and most compiled gadget rows keep a premise on the source row. The theorem of the whole program has its own composition. | [Exact scope](Semantic/Compilation/README.md) |

## A small cost cross-check

The paper’s primitive lookup construction splits six address bits into two groups of three. Power products cost 8 ANDs and their cross terms cost 49 multi-target Toffolis: **57** total. The aggregate reference formula instead gives **56**:

```python
address_bits = 6
entries = 1 << address_bits
primitive_count = entries - address_bits - 1        # 57
aggregate_count = entries - entries.bit_length() - 1  # 56
print(primitive_count, aggregate_count)
```

These are the formulas in `facto/operations/lookup/main1_print_lookup_cost_table.py` and `facto/algorithm/prep/_execution_config.py` in the [official archive](https://zenodo.org/records/15347487).

## Reproduce or inspect

Run from the repository root with the [project prerequisites](../../../README.md):

```sh
lake build FormalRV.Targets.Gidney2025
```

The default `lake build` checks the core, so use this explicit paper target. It includes RSA-2048 certificate checking and can be substantial.

For physical resources, start from the [resource guide](Resource/README.md). It has the [installed result](Resource/Inputs/Standard/README.md) (6.750 days on 1,054,000 qubits), the [memory-tails point](Resource/Inputs/Counterfactual_q1054k_guard_windows/README.md) (6.65 days, another VM mode) and the [paper's own 1,000,000 qubits](Resource/Inputs/PaperMachine_q1M/README.md) (18.86 days, the workspace of the yoked code not charged). Each page lists its inputs, md5s and commands.

Program stages here are folders. Read their joined text through `scripts/program_sources.py`; individual members are not standalone programs. The root holds the source, the `.qppm`, the verified chain’s hot `.qec` and the audited listing `Gidney2025.sysprog/` (md5 `2bc9b096`, 6.750 days on 1,054,000 qubits, the System row of the runtime hierarchy; [machine and verdict](Resource/Inputs/Standard/README.md)). The listing is not compiled from the root `.qec`: it is compiled, with derived contracts, from the cold `.qec` of the [strict point](Resource/Inputs/Strict_q1054k_shares/README.md), lowered from the root `.qppm`; that folder holds its recipe. The memory-tails listing (6.65 days, md5 `435ce8a5`, from the `.qppm` before `S-ACCX-OPEN`) is with its own point, [`Counterfactual_q1054k_guard_windows`](Resource/Inputs/Counterfactual_q1054k_guard_windows/README.md); its recipe is refused by the compiler since `14263282`, which charges the yoked rounds' classical data.
