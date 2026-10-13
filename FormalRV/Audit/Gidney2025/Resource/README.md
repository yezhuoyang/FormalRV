# Gidney2025 · physical resources and logical counts

[Paper audit](../README.md) · [Semantic proof](../Semantic/README.md) · [Machine derivation](Inputs/Paper/README.md)

**Every gap against the paper, attributed:** [Reports/GAP_ATTRIBUTION.md](Reports/GAP_ATTRIBUTION.md) (runtime by loop, operation and AND; qubits by region; logical qubits by register).

**Latest whole-program result: 2026-10-12.** With a yoked block decoded patch by patch after a merge (the staged option `cell-decode`; owner decision: within the VM's design, consistent with the paper, and no design specific to this paper), the VM validates the cold-storage schedule at **7.83 days and 1,047,739 peak qubits** on the paper machine raised to 1,048,000 qubits ([point](Inputs/Counterfactual_q1048k_cell_decode/README.md)): 4.4% less time than the point before, with the same peak. The patches are derived from the code's declared checks, and each decode job states the window of its own block's rounds; the option has no Lean statement. With the merges of a cold block run on its every-round check phase (the lowering option `merge-phase`; 2026-10-12, owner decision, "consistent with the paper": the paper has the streaming "interleaved with the required yoke checks"), the VM validates **8.19 days and 1,047,739 peak qubits** on the same machine ([point](Inputs/Counterfactual_q1048k_merge_phase/README.md)): 3.1% less time than the point before it, with the same peak and reservations. A phased merge extraction has no Lean statement. With two more options of the staged compiler (2026-10-12, owner decision), the VM validates **8.46 days and 1,047,739 peak qubits** on the same machine ([point](Inputs/Counterfactual_q1048k_heavy_route/README.md)): 20.2% less time than the point before it, on the same cold `.qec`. `frame-order` lets the scheduler take a `.qec` record and a compiler-added record as apart, after a compile-time check has proved it for every unit (the three merges of each AND of a lookup no longer run in a row); `heavy-route` packs the 62 heavy checks of the yoked block's round under one route (37.3 µs → 11.8 µs a round, 44 rounds in every transfer between cold and hot storage). Neither option has a Lean statement. With the blocks that are dead after a measurement read out transversally instead of measured by a surgery (the lowering options `gadget-read` and `reset-read`; 2026-10-12, owner decision), the VM validates **10.60 days and 1,047,739 peak qubits** on the same machine ([point](Inputs/Counterfactual_q1048k_reset_read/README.md)): 27.8% less time than the point before it, with the same peak and the same service reservations. `reset-read` has no Lean pass yet. With a factory's workspace released when its ancillas are last used, and not at the end of the gadget (the staged option `prompt-releases`; 2026-10-12, owner decision), the VM validates **14.68 days and 1,047,739 peak qubits** on 1,048,000 qubits ([point](Inputs/Counterfactual_q1048k_prompt_releases/README.md)): 7,786 fewer qubits at the peak than the point before it, in the same time (-0.04%). With the extraction rounds of the logical-ancilla blocks also proved local to their block, so that no round of the surface code requests a route (2026-10-11, owner decision), the VM validates **14.69 days and 1,055,525 peak qubits** on 1,056,000 qubits ([point](Inputs/Counterfactual_q1056k_ancilla_local/README.md)): 4.56% less time than the point before it, for 1,311 more qubits at the peak. With the hot data blocks' rounds alone proved local (2026-10-10, owner decision), the VM validates **15.39 days and 1,054,214 peak qubits** on 1,055,000 qubits ([point](Inputs/Counterfactual_q1055k_local/README.md)), on the program as repaired on 2026-10-11 (soundness finding S2: 21,696 primes; [instance](Inputs/Instance/README.md)). Before the repair the same recipe gave 15.35 days: 0.75 days faster than with those rounds routed, for 3,826 more qubits at the peak. Every figure below that is dated before 2026-10-11 is of the program before the repair, and reproduces at the commit its point's README names. With them routed, and streamed decodes whose latency grows with the job (`decoder_latency_model: 10000 + 1000*n/624 ns`, owner decision), the VM validates **16.11 days and 1,050,388 peak qubits** on 1,051,000 qubits ([point](Inputs/Counterfactual_q1051k_stream/README.md)). Our earlier decoder model, which charged a decode's whole input after its last round, was 3.92 of the previous 19.05 days ([gap study §2.9](Reports/GAP_ATTRIBUTION.md#29-merged-surgery-rounds-and-the-decoder-model-measured-2026-10-10)). With the yoked code's outer-check workspace charged and batch decodes, the VM validates **19.05 days and 1,050,388 peak qubits** on the same machine ([point](Inputs/Counterfactual_q1051k_ws/README.md)). At its own 1,000,000 qubits the paper machine refuses: the maintained baseline alone is 1,006,543. The excess over one million is our hot-register layout. **Without that workspace, on the paper's own machine:** The VM accepts the cold-storage schedule, compiled through the verified chain, on the paper machine at its own 1,000,000 qubits, with an AutoCCZ factory contract of ours. Its resource upper bounds are **18.86 days and 994,486 peak qubits** ([point](Inputs/PaperMachine_q1M/README.md)). This needs two changes: the phase gradient on the discrete-log register's blocks (Lean repaired, `bdd1c8cc`), and the staged option `program-room` ([gap study §3.4](Reports/GAP_ATTRIBUTION.md#34-on-the-papers-machine-1000000-qubits-measured-2026-10-09)). Before that, the program needed 1,500,000 qubits: 19.21 days and 1,114,390 peak qubits ([point](Inputs/Counterfactual_q1500k_accx/README.md)). Telescoped power-product levels (`b95781ca`) took the S-CCX program from 57.17 to 39.64 days ([point](Inputs/Counterfactual_q1500k_sccx/README.md#history-of-this-point)); one grid per phaseup, instead of one pass per output bit, to 28.42 days ([point](Inputs/Counterfactual_q1500k_parity/README.md)); removing three costs of ours, measured one by one in the [gap study](Reports/GAP_ATTRIBUTION.md#6-counterfactual-measurements), to 19.21 days. No other machine service limit is raised. The first verdict on this listing (2026-10-08) reported 1,602,223 peak qubits: the VM over-reserved guarded blocks, fixed in `9dabe3ba` (see the [ledger, 2026-10-08](Reports/FAITHFULNESS_LEDGER.md#findings-added-2026-10-08-toffoli-count-attributed-formalrv-cd)).

## Read the result with its machine

| Run | Machine change | Result | How to reproduce |
|---|---|---|---|
| 2026-10-12, a yoked block decoded patch by patch (current) | Qubits → 1,048,000; `decoder_latency_model` as below; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 676,820,752,989,379 ns = 7.83 d; 1,047,739 peak qubits (VM `33982b32`). The cold `.qec` and the machine are the row below's; the staged recipe has `cell-decode` in addition | [Inputs and commands](Inputs/Counterfactual_q1048k_cell_decode/README.md) |
| 2026-10-12, cold merges on the inner check phase | Qubits → 1,048,000; `decoder_latency_model` as below; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 707,791,297,846,569 ns = 8.19 d; 1,047,739 peak qubits (VM `33982b32`). The cold `.qec` is lowered with `merge-phase` in addition; the machine and the staged recipe are the row below's | [Inputs and commands](Inputs/Counterfactual_q1048k_merge_phase/README.md) |
| 2026-10-12, record areas proved apart and heavy checks under one route | Qubits → 1,048,000; `decoder_latency_model` as below; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 730,802,145,689,749 ns = 8.46 d; 1,047,739 peak qubits (VM `33982b32`). The cold `.qec` and the machine are the row below's; the staged recipe has `frame-order` and `heavy-route` in addition | [Inputs and commands](Inputs/Counterfactual_q1048k_heavy_route/README.md) |
| 2026-10-12, dead blocks read out | Qubits → 1,048,000; `decoder_latency_model` as below; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 915,945,758,248,417 ns = 10.60 d; 1,047,739 peak qubits (VM `33982b32`). The cold `.qec` is lowered with `gadget-read` and `reset-read`; the machine and the staged recipe are the row below's | [Inputs and commands](Inputs/Counterfactual_q1048k_reset_read/README.md) |
| 2026-10-12, releases not moved late | Qubits → 1,048,000; `decoder_latency_model` as below; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,268,697,381,020,629 ns = 14.68 d; 1,047,739 peak qubits (VM `33982b32`). The same recipe on 1,056,000 qubits: 1,268,361,976,047,829 ns, the same peak | [Inputs and commands](Inputs/Counterfactual_q1048k_prompt_releases/README.md) |
| 2026-10-11, logical-ancilla rounds without routes | Qubits → 1,056,000; `decoder_latency_model` as below; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,269,245,457,103,649 ns = 14.69 d; 1,055,525 peak qubits (VM `33982b32`). Compiled for 1,055,000 the VM refuses (peak 1,055,525) | [Inputs and commands](Inputs/Counterfactual_q1056k_ancilla_local/README.md) |
| 2026-10-10, data rounds without routes | Qubits → 1,055,000; `decoder_latency_model` as below; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,329,924,602,133,029 ns = 15.39 d; 1,054,214 peak qubits (VM `33982b32`; the repaired program, re-recorded 2026-10-11; before the repair 15.35 d). Compiled for 1,051,000 the VM refuses (peak 1,054,214) | [Inputs and commands](Inputs/Counterfactual_q1055k_local/README.md) |
| 2026-10-10, streamed decodes | Qubits → 1,051,000; `decoder_latency_model: 10000 + 1000*n/624 ns`; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,391,551,526,185,451 ns = 16.11 d; 1,050,388 peak qubits (VM `bdc535d0`, which reads the latency model) | [Inputs and commands](Inputs/Counterfactual_q1051k_stream/README.md) |
| 2026-10-10, yoked workspace charged | Qubits → 1,051,000; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,645,788,084,223,391 ns = 19.05 d; 1,050,388 peak qubits. At 1,000,000 the compiler refuses (baseline 1,006,543) | [Inputs and commands](Inputs/Counterfactual_q1051k_ws/README.md) |
| 2026-10-10, the paper's machine, workspace not charged | None: 1,000,000 qubits; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,629,848,364,870,939 ns = 18.86 d; 994,486 peak qubits (installed VM `9dabe3ba`) | [Inputs and commands](Inputs/PaperMachine_q1M/README.md) |
| 2026-10-09, AutoCCZ corrections | Qubits → 1,500,000; `factory_autoccz` contract (ours) | `RESOURCE_VALIDATED`: 1,659,928,715,609,605 ns; 1,114,390 peak qubits (installed VM `9dabe3ba`) | [Inputs and commands](Inputs/Counterfactual_q1500k_accx/README.md) |
| 2026-10-09, record-parity phaseups | Qubits → 1,500,000 | `RESOURCE_VALIDATED`: 2,455,618,125,564,004 ns; 1,116,399 peak qubits | [Inputs and commands](Inputs/Counterfactual_q1500k_parity/README.md) |
| 2026-10-09, S-CCX | Qubits → 1,500,000 | the same peak and services: 3,424,616,790,293,988 ns (57.17 d before the scheduler fix) | [Inputs and commands](Inputs/Counterfactual_q1500k_sccx/README.md) |
| 2026-10-09, fan8 | Qubits → 1,500,000 | the same figures; the same schedule from the pre-switch `.qppm` | [Inputs and commands](Inputs/Counterfactual_q2M/README.md) |
| 2026-10-07, fan7 | Qubits → 1,500,000 | Superseded (provisional fan-out pass): same runtime, 1,324,152 peak qubits | [Historical replay](Inputs/Counterfactual_q1500k/README.md) |
| 2026-10-06 | Qubits → 3,000,000; classical bandwidth → 2,000,000 bits/µs | Historical 63.1 days; predates later VM fixes | [Historical replay](Inputs/Counterfactual_q3M_cdb/README.md) |

The current quoted result is an envelope over bounded table values and optional branches, in **measured-services mode**. The VM derives service demands from bodies instead of relying on the loose gadget resource declarations. It validates resource admission of the printed schedule; it does not prove that this is the fastest schedule. The fused fan-out pass that produced the `.qec` is proved in Lean; the staged `.qec` → `.sysprog` scheduler is checked by the compiler’s checkers and the VM, without an end-to-end Lean theorem.

For the current point, all reported services fit their declared limits:

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,298 | 1,550 |
| Classical data, bits/µs | 852,352 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 317,807 | 461,136 |
| Ancilla supply, qubits/µs | 1,365,920 | 1,844,544 |
| Factories | 1 | 6 |

Evidence: the saved [VM report](Inputs/Counterfactual_q1048k_cell_decode/vm_local_q1048k_33982b32.json) of the VM `33982b32`. The verdict of the point before, [`Counterfactual_q1055k_local`](Inputs/Counterfactual_q1055k_local/README.md), was re-recorded on 2026-10-11 after the compiler fix `e794b997` (soundness finding S11: ten encoded blocks of `gidneyCompare` were printed without `patch`; with the fix the runtime, the peak and every service are the same and the block-time totals rise by 0.0012%). Re-recorded once more that day after the compiler fix `7a7f335c` (soundness finding S15: a guarded block started before the read of its selector had ended, at 101 of that listing's 106 guards; with the fix none does, and the run time rises by 8.11 s per shot, +0.00061%, with the same peak and services). The point folders older than these two were recorded before both fixes: each of their listings has the same ten requests without `patch` and the same early guards, and they have not been compiled or validated again. The routing service is still reserved to its limit by what keeps routes: the rounds of the yoked cold storage and every gate between blocks. A streamed decode holds enough decoders for each job to finish before the next arrives, so more are busy at once than at the batch point (632).

## How the program fits the paper machine

The paper saves space with 1,280 cold logical qubits. The cold implementation uses seven `[[30976,194,44]]` yoked blocks. Until 2026-10-10 it kept 511 hot surface blocks beside them:

```math
Q_{\rm maintained}=511(625+624)+7(30976+30720+62)=1{,}070{,}545.
```

That already exceeded one million before operation-specific workspace and factories were added. The excess was **our disjoint register layout**, not evidence that the paper cannot fit: its board uses far fewer hot patches.

The 96 gradient blocks serve only the final frequency measurement, after the modular exponentiation has returned the discrete-log register to |0⟩. The program now puts the gradient on those blocks (`bdd1c8cc`), leaving 415 hot blocks:

```math
Q_{\rm maintained}=415(625+624)+7(30976+30720+62)=950{,}641.
```

The program's own requests add at most 43,845 at the peak, packed within the 49,359 left by the staged option `program-room`: **994,486** ([gap study §3.4](Reports/GAP_ATTRIBUTION.md#34-on-the-papers-machine-1000000-qubits-measured-2026-10-09)). With the yoked code's outer-check workspace charged (§3.3), the workspace patches of the seven instances add 55,902 to the baseline (1,006,543) and the peak is 1,050,388: 5.0% over one million ([point](Inputs/Counterfactual_q1051k_ws/README.md)). That excess is our hot-register layout: three blocks per arithmetic bit and every register kept live.

This example also explains why counting only data qubits is unsound for capacity: the data register is **476,207**, but maintaining its codes requires **474,434 additional measurement qubits**. The compiler’s earlier data-only check was repaired to include them.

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
