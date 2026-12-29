# Gidney2025 · physical resources and logical counts

[Paper audit](../README.md) · [Semantic proof](../Semantic/README.md) · [Machine derivation](Inputs/Paper/README.md)

**Every gap against the paper, attributed:** [Reports/GAP_ATTRIBUTION.md](Reports/GAP_ATTRIBUTION.md) (runtime by loop, operation and AND; qubits by region; logical qubits by register).

**Installed result: 6.750 days and 1,053,667 peak qubits** on 1,054,000 qubits. The VM judged it in strict mode (`--require-specs`), at the 20,980-prime instance and on the machine of the seven-audit standard ([machine and verdict](Inputs/Standard/README.md), [cold QEC](Inputs/Strict_q1054k_shares/README.md), [instance](Inputs/Instance/README.md)). Every Toffoli goes through one CCZ-type state (`docs/design/CCZ_SELECTION_PASS.md` §8.16). The listing is the audit root's `Gidney2025.sysprog/`.

**In the VM's mode `--memory-tails`: 6.65 days**, with the same peak ([point](Inputs/Counterfactual_q1054k_guard_windows/README.md)). In this mode a loop trip in flight is charged what it still holds, not its whole peak. The staged options `wide-loops` and `guard-windows` of this listing have no Lean statement. A factory contract of ours serves the |Y+> states, and a factory's workspace is counted without the tiles its output lands on.

**On the paper's own 1,000,000 qubits: 18.86 days and 994,486 peak qubits** ([point](Inputs/PaperMachine_q1M/README.md)), with an AutoCCZ factory contract of ours and without the workspace of the yoked code's outer checks. With that workspace the maintained baseline alone is 1,006,543 qubits and the compiler refuses the machine. The excess over one million is our hot-register layout.

## Read the result with its machine

| Run | Machine change | Result | How to reproduce |
|---|---|---|---|
| Installed, strict mode | Qubits → 1,054,000; `decoder_latency_model: 9450 + 1000*n/624 ns`; factory contracts of ours | `RESOURCE_VALIDATED`: 583,201,379,307,414 ns = 6.750 d; 1,053,667 peak qubits | [Inputs and commands](Inputs/Standard/README.md) |
| Mode `--memory-tails` | Qubits → 1,054,000; `decoder_latency_model: 10000 + 1000*n/624 ns`; factory contracts of ours | `RESOURCE_VALIDATED` with `memory_tails: true`: 574,585,943,241,604 ns = 6.65 d; 1,053,667 peak qubits | [Inputs and commands](Inputs/Counterfactual_q1054k_guard_windows/README.md) |
| The paper's machine, workspace not charged | None: 1,000,000 qubits; `factory_autoccz` contract of ours | `RESOURCE_VALIDATED`: 1,629,848,364,870,939 ns = 18.86 d; 994,486 peak qubits | [Inputs and commands](Inputs/PaperMachine_q1M/README.md) |

The [gap study](Reports/GAP_ATTRIBUTION.md) has a table of what each compiler option and each change of the program contributed.

The current quoted result is an envelope over bounded table values and optional branches, in **measured-services mode**. The VM derives service demands from bodies instead of relying on the loose gadget resource declarations. It validates resource admission of the printed schedule; it does not prove that this is the fastest schedule. The fused fan-out pass that produced the `.qec` is proved in Lean; the staged `.qec` → `.sysprog` scheduler is checked by the compiler’s checkers and the VM, without an end-to-end Lean theorem.

For the installed result, all reported services fit their declared limits:

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,486 | 1,537 |
| Classical data, bits/µs | 821,354 | 922,272 |
| Qubit routing, qubits/µs | 121,200 | 121,680 |
| Parallel gates | 287,889 | 461,136 |
| Ancilla supply, qubits/µs | 1,188,292 | 1,844,544 |
| Factories | 6 | 6 |

Evidence: the saved [VM report](Inputs/Standard/vm.json).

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

The program's own requests add at most 43,845 at the peak, packed within the 49,359 left by the staged option `program-room`: **994,486** ([gap study §3.4](Reports/GAP_ATTRIBUTION.md#34-on-the-papers-machine-1000000-qubits-measured-2026-10-09)). With the yoked code's outer-check workspace charged (§3.3), the workspace patches of the seven instances add 55,902 to the baseline (1,006,543) and the peak is 1,050,388: 5.0% over one million. That excess is our hot-register layout: three blocks per arithmetic bit and every register kept live.

This example also explains why counting only data qubits is unsound for capacity: the data register is **476,207**, but maintaining its codes requires **474,434 additional measurement qubits**. The compiler’s earlier data-only check was repaired to include them.

## From a count to a physical result

```mermaid
flowchart LR
    A[Parsed logical resource columns] --> B[Logical cost proofs]
    C[Code families + machine + layout] --> D[Physical schedule]
    D --> E[VM: lifetimes, timing, capacities]
    B -. separate obligations .-> E
```

A count such as “one lookup” leaves unanswered how many targets it touches, which code stores them, when it decodes, and whether another operation can share the resources. The [gap study](Reports/GAP_ATTRIBUTION.md) follows these differences. The [paper audit’s gap table](../README.md#gaps-assumptions-and-differences) separates paper assumptions from our choices and missing checks.

Physical result limits also include route-before-gate validation, contracted factory internals and the missing schedule-instantiated numeric noise bound. The 10 µs decoder latency is only one part of the modeled feedback delay.

## Proofs, inputs and tools

| Read this | For |
|---|---|
| [Logical/Gadgets](Logical/Gadgets/README.md) | Source-operation counts composed through gadget calls |
| [Logical/Loop3Step](Logical/Loop3Step/README.md) | The price of the third loop’s step |
| [Logical/Summary](Logical/Summary/README.md) | Parsed definitions and resource-column bindings |
| [Logical/Witnesses](Logical/Witnesses/README.md) | Admissible witnesses; no vacuous cost claims |
| [Paper inputs](Inputs/Paper/README.md) | Paper values versus derived engineering assumptions |
| [Faithfulness ledger](Reports/FAITHFULNESS_LEDGER.md) | Dated findings, fixes and limits; read later updates before early entries |
| [Shared component catalog](../../Resource/PaperInputs/README.md) | Focused code-family checks, not full-paper conclusions |

The paper-point tools are [make_paper_machine.py](Tools/Staged/make_paper_machine.py), [make_paper_inputs.py](Tools/Staged/make_paper_inputs.py), [cost exploration](Tools/GridSearch/gidney2025_cost.py) and [prime selection](Tools/GridSearch/prime_set.py). Use the pinned replay guides for reproducing a saved result; regenerating inputs at HEAD may produce different artifacts.

The old Surface25 system proof set was retired in October 2026; its historical status does not certify the current cold schedule.
