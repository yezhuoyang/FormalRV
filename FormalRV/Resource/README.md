# Resource: syntactic counters and layer runtimes

[FormalRV](../../README.md) · [Hierarchical runtime](../../docs/design/HIERARCHICAL_RUNTIME.md) · [Resource VM](../../ftq_vm/README.md) · [Paper audits](../Audit/README.md)

Resource statements about program text, kept apart from what the program computes. The counters at the top
level walk the syntax of one circuit IR (`Gate`, `BaseUCom`, Pauli rotations, PPM programs, QEC physical
circuits) and prove how each count composes. [`Runtime/`](Runtime) defines the runtime of a `.prog`, `.qppm`
or `.qec` stage: the longest path of its dependency graph under the primitive durations the layer assumes.
The `.sysprog` stage is timed by the resource VM against a machine, not here. Every paper's
`Audit/<Paper>/Resource/Runtime/HierarchicalRuntime.lean` imports `Runtime/WrittenSpec.lean`; the counters are
imported by modules of `PPM`, `PauliRotation`, `QPE`, `QEC` and `QParamSpecPPM`.

## Example

A layer's assumptions are a `.services` file: a tick and one exact duration per service
(`FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.qppm.services`, first lines; its `assumption` lines
cite the paper and are skipped by the reader):

```text
services CainXu2026.qppm
tick 1000000/3 ns
service joint_pauli_product_measurement 40000000/3 ns
service single_qubit_measurement 1000000 ns
```

The paper's Lean module reads it and the written bound of the stage:

```lean
runtime_services qppmServices from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.qppm.runtime"
```

Concurrency caps, factory pools and batch supply are not layer assumptions; the VM checks them at System.

## Layout

| Path | Holds |
|---|---|
| `GateCount.lean` | Counters of the reversible `Gate` IR (`countT`, `countToffoli`, `gateCount`, `depth`, `width`); `countT_eq_seven_countToffoli` |
| `UComCount.lean` | Counters of the unitary `BaseUCom` IR (`oneQCountU`, `cnotCountU`, `gateCountU`, `widthU`) and their laws over `seq` |
| `ControlCount.lean` | Counts of the control compiler `BaseUCom.control` (`gateCountU_control`, `control_ne_self`) |
| `RotationCount.lean` | Counters of the Pauli-rotation IR (`countPi8`, `countRot`, `rotDepth`) |
| `PPMCount.lean` | Counters of the PPM program IR (`countMeas`, `countMagic`), additive over concatenation |
| `QECCircuitCount.lean` | Counters of `QEC.Circuit.PhysCircuit` (`cxCountC`, `measCountC`, `widthC`); data and ancilla qubits are disjoint |
| `Interface.lean` | `HasResourceCount`: the CNOT and gate counts every IR exposes |
| `Runtime/Schedule.lean` | Events, services, start-time certificates (`DepsOK`, `CapOK`, `SupplyOK`, `Valid`), `makespan`, and their meaning `execution_meets_makespan` |
| `Runtime/LongestPath.lean` | `longestPath`, the earliest-start makespan: `longestPath_attained`, `longestPath_le_makespan` |
| `Runtime/Compose.lean` | Composition of unit certificates: `depsOK_append_frontier`, `valid_chain`, `valid_of_rename`, `iter_skip` |
| `Runtime/Spec.lean`, `Runtime/WrittenSpec.lean` | The written bound `Satisfies`, `satisfies_chain`; the commands `runtime_services` and `runtime_bound` |
| `Runtime/Regressions.lean` | Corrected formulas as theorems: `barrier_is_not_asynchronous`, `static_branch_worst_case`, `premature_consumer_refused`, `bestBound` |
| `Runtime/FactorySupply.lean` | The supply lemma of the VM's factory rule (`ready_by_request`, `period_needed`) and the consumed-batch bound (`consumed_batch_ready`) |

A counter module imports only `Core`, other `Resource` modules and the leaf IR it counts (rule R3 of
`compiler/tools/import_rules.ml`). Count theorems of particular gadgets live with the gadgets, for example
`QEC/Circuit/ExtractionCount.lean`.

## Entry points

- `longestPath` with `longestPath_le_makespan`: the audited runtime of a layer, and no certificate that keeps
  the dependencies finishes sooner.
- `runtime_services NAME from "<file>"` and `runtime_bound NAME from "<file>"`: read a stage's assumptions
  and bound; a new paper follows [HIERARCHICAL_RUNTIME.md](../../docs/design/HIERARCHICAL_RUNTIME.md).
- The OCaml checker of record for whole programs is
  `compiler/analysis/system_sensitivity/hierarchical_runtime/` (`export_hierarchy.exe --hrs both|pin`);
  `Runtime/Schedule.lean` is the reference for its check of a schedule (`unit_schedule.ml`).
- `HasResourceCount` and the per-IR counters above.

## Check

```sh
lake build FormalRV.Resource.Interface FormalRV.Resource.ControlCount FormalRV.Resource.QECCircuitCount FormalRV.Resource.PPMCount FormalRV.Resource.RotationCount
lake build FormalRV.Resource.Runtime.Regressions FormalRV.Resource.Runtime.WrittenSpec FormalRV.Resource.Runtime.FactorySupply
ocaml compiler/tools/import_rules.ml
cd compiler && dune test analysis/system_sensitivity/hierarchical_runtime
```

A paper's runtime module is checked with `lake env lean FormalRV/Audit/<Paper>/Resource/Runtime/HierarchicalRuntime.lean`.
