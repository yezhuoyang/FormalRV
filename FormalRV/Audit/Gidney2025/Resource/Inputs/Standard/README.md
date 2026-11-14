# Gidney2025: the System row on the machine of the seven-audit standard

[Resource findings](../../README.md) · [Cold QEC and the machine before](../Strict_q1054k_shares/README.md) · [System row](../../Reports/HierarchicalRuntime/Gidney2025.system.json)

[`Gidney2025.machine`](Gidney2025.machine) (md5 `527e7d89cc87228d372cb76e805d47a7`) is the machine of the System
row. It follows the standard the owner set on 10 November 2026 for the machines of all seven audits (ResourceVC,
supplement table `tab:machine-standard`): a value the paper states comes first, then a value computed from the
paper's numbers, then one shared value per hardware type; capacities are sized from the paper's board.

The fields that differ from [`../Strict_q1054k_shares/local_q1054k.machine`](../Strict_q1054k_shares/local_q1054k.machine),
the strict point's machine before the standard:

| Field | Before | Standard | Source |
|---|---:|---:|---|
| `decoder_latency_ns` | 10,000 ns | 9,450 ns | computed: the paper's 10 µs reaction time less the shared 550 ns superconducting readout |
| `decoder_latency_model` | 10000 + 1000·n/624 ns | 9450 + 1000·n/624 ns | the same base latency, the same load term |
| `decoders` | 1,550 | 1,537 | board: one decoder per block |

Every other field is as before: 1,054,000 qubits (the program's peak), the paper's 1 µs cycle and six
factories, and the shared superconducting gate, readout, reset and route times.

## The run

| Item | Value |
|---|---|
| QEC | the cold-storage program [`../Strict_q1054k_shares/Gidney2025.qec/`](../Strict_q1054k_shares/README.md), joined md5 `c14e4090` |
| Execution inputs | [`../Instance/rsa2048.inputs`](../Instance/README.md), the 20,980-prime instance of 2026-11-02 (md5 `713d6f4c`) |
| Compiler | `qec_sys_staged` of `115b66508`, the recipe of `Gidney2025.system.json`; with the machine before, the same compiler, recipe and inputs reproduce the listing of record `bd062f26` byte for byte (703 s, 2.9 GB) |
| Listing | the audit root's `Gidney2025.sysprog/`, joined md5 `2bc9b0968a731a86e12f78cc36d113c8` (630 s, 2.6 GB); [`compile.report.json`](compile.report.json) |
| VM | `0a2ebfcc`, `--json --validate-resources --require-specs --provenance` (`OCAMLRUNPARAM=s=8M,o=60`, `FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`): [`vm.json`](vm.json), the VM's output with its two path strings set to the installed paths |
| Verdict | `RESOURCE_VALIDATED`: 583,201,379,307,414 ns (6.750 days, ×0.9948 of the 6.785 days on the machine before), peak 1,053,667 qubits; 1,486 decoders, 287,889 gates, 6 factories, 821,354 bits/µs of classical data, 121,200 qubits/µs of routing, 1,188,292 qubits/µs of ancilla supply (3,920 cpu-s, 5.7 GB) |
