# Gidney2025 · physical resources and logical counts

[Paper audit](../README.md) · [Semantic proof](../Semantic/README.md) · [Machine derivation](Inputs/Paper/README.md)

**Latest recorded whole-program result: 2026-10-07, provisional.** The saved VM run accepted the stored cold-storage schedule on the paper machine with its qubit capacity raised to 1,500,000. Its resource upper bounds are **57.17 days and 1,324,152 peak qubits**. No other machine service limit is raised in this run.

## Read the result with its machine

| Run | Machine change | Result | How to reproduce |
|---|---|---|---|
| Paper target | None: 1,000,000 qubits | Our cold layout cannot fit even its maintained baseline | [Capacity calculation below](#why-the-paper-machine-refuses-our-layout) |
| 2026-10-07, fan7 | Qubits → 1,500,000 | `RESOURCE_VALIDATED`: 4,939,112,097,804,232 ns; 1,324,152 peak qubits | [Inputs and commands](Inputs/Counterfactual_q1500k/README.md) |
| 2026-10-06 | Qubits → 3,000,000; classical bandwidth → 2,000,000 bits/µs | Historical 63.1 days; predates later VM fixes | [Historical replay](Inputs/Counterfactual_q3M_cdb/README.md) |

The current quoted result is an envelope over bounded table values and optional branches, in **measured-services mode**. The VM derives service demands from bodies instead of relying on the loose gadget resource declarations. It validates resource admission of the printed schedule; it does not prove that this is the fastest schedule or that its provisional fused compiler pass preserves the source semantics.

For fan7, all reported services fit their declared limits:

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 716 | 1,550 |
| Classical data, bits/µs | 907,062 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 371,243 | 461,136 |
| Ancilla supply, qubits/µs | 1,545,984 | 1,844,544 |
| Factories | 2 | 6 |

Evidence: the saved [fan7 VM report](Inputs/Counterfactual_q1500k/vm_a10cb1c0_fan7.json), produced by VM `a10cb1c0` from staged compiler `c0eb276e`. Later compiler fixes are not retroactive validation of that listing.

## Why the paper machine refuses our layout

The paper saves space with 1,280 cold logical qubits. The cold implementation now uses seven `[[30976,194,44]]` yoked blocks, alongside 511 hot surface blocks:

```math
Q_{\rm maintained}=511(625+624)+7(30976+30720+62)=1{,}070{,}545.
```

This already exceeds one million before operation-specific workspace and factories are added. The VM’s scheduled peak is larger still. The excess is primarily **our disjoint register layout**, not evidence that the paper cannot fit: its board uses far fewer hot patches. Cold storage itself is supported; the older “all registers are hot” limitation is historical.

This example also explains why counting only data qubits is unsound for capacity: the data register is **536,207**, but maintaining its codes requires **534,338 additional measurement qubits**. The compiler’s earlier data-only check was repaired to include them.

## From a count to a physical result

```mermaid
flowchart LR
    A[Parsed logical resource columns] --> B[Logical cost proofs]
    C[Code families + machine + layout] --> D[Physical schedule]
    D --> E[VM: lifetimes, timing, capacities]
    B -. separate obligations .-> E
```

A count such as “one lookup” leaves unanswered how many targets it touches, which code stores them, when it decodes, and whether another operation can share the resources. The [runtime attribution](Reports/RUNTIME_ATTRIBUTION.md) follows these differences. The [paper audit’s gap table](../README.md#gaps-assumptions-and-differences) separates paper assumptions from our choices and missing checks.

The saved VM `a10cb1c0` predates the [later case-arm timing and record-causality findings](../../GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md#1-summary). The report identifies affected case shapes in all three papers; Gidney2025 must be replayed after those fixes before its admission is treated as current. This is a separate qualification from the compiler proof gap.

Physical result limits also include the provisional fusion proof, route-before-gate validation, contracted factory internals and the missing schedule-instantiated numeric noise bound. The 10 µs decoder latency is only one part of the modeled feedback delay.

## Proofs, inputs and tools

| Read this | For |
|---|---|
| [Logical/Gadgets](Logical/Gadgets/README.md) | Source-operation counts composed through gadget calls |
| [Logical/Loop3A2](Logical/Loop3A2/README.md) | Third-step repair candidate costs and their scope |
| [Logical/Summary](Logical/Summary/README.md) | Parsed definitions and resource-column bindings |
| [Logical/Witnesses](Logical/Witnesses/README.md) | Admissible witnesses; no vacuous cost claims |
| [Paper inputs](Inputs/Paper/README.md) | Paper values versus derived engineering assumptions |
| [Faithfulness ledger](Reports/FAITHFULNESS_LEDGER.md) | Dated findings, fixes and limits; read later updates before early entries |
| [Shared component catalog](../../Resource/PaperInputs/README.md) | Focused code-family checks, not full-paper conclusions |

The paper-point tools are [make_paper_machine.py](Tools/Staged/make_paper_machine.py), [make_paper_inputs.py](Tools/Staged/make_paper_inputs.py), [cost exploration](Tools/GridSearch/gidney2025_cost.py) and [prime selection](Tools/GridSearch/prime_set.py). Use the pinned replay guides for reproducing a saved result; regenerating inputs at HEAD may produce different artifacts.

The old Surface25 system proof set was retired in October 2026; its historical status does not certify the current cold schedule.
