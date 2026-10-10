# Gidney2025 · physical resources and logical counts

[Paper audit](../README.md) · [Semantic proof](../Semantic/README.md) · [Machine derivation](Inputs/Paper/README.md)

**Every gap against the paper, attributed:** [Reports/GAP_ATTRIBUTION.md](Reports/GAP_ATTRIBUTION.md) (runtime by loop, operation and AND; qubits by region; logical qubits by register).

**Latest whole-program result: 2026-10-09, Toffolis through `|AutoCCZ>`, on the installed VM.** The VM accepts the cold-storage schedule, compiled through the verified chain, on the paper machine with its qubit capacity raised to 1,500,000 and an AutoCCZ factory contract of ours. Its resource upper bounds are **19.21 days and 1,114,390 peak qubits** ([point](Inputs/Counterfactual_q1500k_accx/README.md)). Telescoped power-product levels (`b95781ca`) took the S-CCX program from 57.17 to 39.64 days ([point](Inputs/Counterfactual_q1500k_sccx/README.md#history-of-this-point)); one grid per phaseup, instead of one pass per output bit, to 28.42 days ([point](Inputs/Counterfactual_q1500k_parity/README.md)); removing three costs of ours, measured one by one in the [gap study](Reports/GAP_ATTRIBUTION.md#6-counterfactual-measurements), to 19.21 days. No other machine service limit is raised. The first verdict on this listing (2026-10-08) reported 1,602,223 peak qubits: the VM over-reserved guarded blocks, fixed in `9dabe3ba` (see the [ledger, 2026-10-08](Reports/FAITHFULNESS_LEDGER.md#findings-added-2026-10-08-toffoli-count-attributed-formalrv-cd)).

## Read the result with its machine

| Run | Machine change | Result | How to reproduce |
|---|---|---|---|
| Paper target | None: 1,000,000 qubits | The installed layout cannot fit even its maintained baseline. A variant whose phase gradient reuses the discrete-log blocks, compiled with `program-room`, is `RESOURCE_VALIDATED`: 1,629,848,364,870,939 ns = 18.86 d; 994,486 peak qubits (2026-10-09; its Lean pins are not repaired yet) | [Capacity calculation below](#why-the-paper-machine-refuses-our-layout); [the variant](Reports/GAP_ATTRIBUTION.md#34-on-the-papers-machine-1000000-qubits-measured-2026-10-09) |
| 2026-10-09, AutoCCZ corrections (current) | Qubits → 1,500,000; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,659,928,715,609,605 ns; 1,114,390 peak qubits (installed VM `9dabe3ba`) | [Inputs and commands](Inputs/Counterfactual_q1500k_accx/README.md) |
| 2026-10-09, record-parity phaseups | Qubits → 1,500,000 | `RESOURCE_VALIDATED`: 2,455,618,125,564,004 ns; 1,116,399 peak qubits | [Inputs and commands](Inputs/Counterfactual_q1500k_parity/README.md) |
| 2026-10-09, S-CCX | Qubits → 1,500,000 | the same peak and services: 3,424,616,790,293,988 ns (57.17 d before the scheduler fix) | [Inputs and commands](Inputs/Counterfactual_q1500k_sccx/README.md) |
| 2026-10-09, fan8 | Qubits → 1,500,000 | the same figures; the same schedule from the pre-switch `.qppm` | [Inputs and commands](Inputs/Counterfactual_q2M/README.md) |
| 2026-10-07, fan7 | Qubits → 1,500,000 | Superseded (provisional fan-out pass): same runtime, 1,324,152 peak qubits | [Historical replay](Inputs/Counterfactual_q1500k/README.md) |
| 2026-10-06 | Qubits → 3,000,000; classical bandwidth → 2,000,000 bits/µs | Historical 63.1 days; predates later VM fixes | [Historical replay](Inputs/Counterfactual_q3M_cdb/README.md) |

The current quoted result is an envelope over bounded table values and optional branches, in **measured-services mode**. The VM derives service demands from bodies instead of relying on the loose gadget resource declarations. It validates resource admission of the printed schedule; it does not prove that this is the fastest schedule. The fused fan-out pass that produced the `.qec` is proved in Lean; the staged `.qec` → `.sysprog` scheduler is checked by the compiler’s checkers and the VM, without an end-to-end Lean theorem.

For the current point, all reported services fit their declared limits:

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 716 | 1,550 |
| Classical data, bits/µs | 907,694 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 372,915 | 461,136 |
| Ancilla supply, qubits/µs | 1,565,792 | 1,844,544 |
| Factories | 1 | 6 |

Evidence: the saved [VM report](Inputs/Counterfactual_q1500k_accx/vm_accx_q1500k_9dabe3ba.json) of the installed VM `9dabe3ba`.

## Why the paper machine refuses our layout

The paper saves space with 1,280 cold logical qubits. The cold implementation now uses seven `[[30976,194,44]]` yoked blocks, alongside 511 hot surface blocks:

```math
Q_{\rm maintained}=511(625+624)+7(30976+30720+62)=1{,}070{,}545.
```

This already exceeds one million before operation-specific workspace and factories are added. The VM’s scheduled peak is larger still. The excess is primarily **our disjoint register layout**, not evidence that the paper cannot fit: its board uses far fewer hot patches. Cold storage itself is supported; the older “all registers are hot” limitation is historical.

The 96 gradient blocks serve only the final frequency measurement, after the modular exponentiation has returned the discrete-log register to |0⟩. A variant that puts the gradient on those blocks has 415 hot blocks and a baseline of 950,641. With the staged option `program-room` it is validated on this machine at 994,486 peak qubits and 18.86 days ([gap study §3.4](Reports/GAP_ATTRIBUTION.md#34-on-the-papers-machine-1000000-qubits-measured-2026-10-09)). It becomes the audited program only when its three changed preconditions are repaired in Lean.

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

The fan8 run includes the record-causality fix A3 and the bounded `case` rule; the older fan7 run (`a10cb1c0`, with B) predates them, and the installed VM reproduces its figures exactly. The [runtime attribution](Reports/RUNTIME_ATTRIBUTION.md#item-by-item-attribution-of-the-5717-days-2026-10-08-formalrv-cd) splits the 57.17 days item by item: 31.3 of them are the shape of our schedule (uniform power-product steps, per-bit phase flips), not the program’s operation counts.

Physical result limits also include route-before-gate validation, contracted factory internals and the missing schedule-instantiated numeric noise bound. The 10 µs decoder latency is only one part of the modeled feedback delay.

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
