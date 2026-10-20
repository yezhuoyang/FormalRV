# Resource counters: read the circuit, count the work

This layer provides reusable structural counters over circuit representations. Semantic proofs establish what a circuit computes; counters establish what that same syntax contains.

## A small example

For a sequential circuit, $`T(C;D)=T(C)+T(D)`$. Physical time need not equal this count times one latency: parallelism, preparation, routing and decoding also constrain the schedule.

Use the [VM](../../ftq_vm/README.md) for a timed machine audit. Do not promote a count identity into a full-paper resource result without the workload and lowering links.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [GateCount.lean](GateCount.lean)
- [UComCount.lean](UComCount.lean)
- [QECCircuitCount.lean](QECCircuitCount.lean)
- [Interface.lean](Interface.lean)
- [ControlCount.lean](ControlCount.lean)
- [PPMCount.lean](PPMCount.lean)
- [RotationCount.lean](RotationCount.lean)

## Layer runtime: the longest path under assumed primitive durations

[Runtime/](Runtime/) gives a layer's runtime its meaning. Above the System layer the schedule is implicit, so the runtime of a `.prog`, `.qppm` or `.qec` stage at its input is the longest path of its dependency graph, with the layer's primitive durations as written assumptions (a `<stage>.services` file: a tick and exact nanosecond durations). Caps, factories and batch supply are System assumptions, checked by the VM. To audit a new paper's stages, follow [docs/design/HIERARCHICAL_RUNTIME.md](../../docs/design/HIERARCHICAL_RUNTIME.md).

- [Schedule.lean](Runtime/Schedule.lean): events, conflicts (shared qubits; record write/read and write/write; never read/read), start-time certificates, `DepsOK`, makespan.
- [LongestPath.lean](Runtime/LongestPath.lean): `longestPath`, the earliest-start makespan; `longestPath_attained` and `longestPath_le_makespan` (every dependency-respecting certificate takes at least as long).
- [Compose.lean](Runtime/Compose.lean): composition by per-qubit ready times and per-record marks without barriers (`depsOK_append_frontier`), barrier composition, translation, renaming and cycle skipping.
- [Spec.lean](Runtime/Spec.lean), [WrittenSpec.lean](Runtime/WrittenSpec.lean): the written bound and its meaning; `runtime_services` and `runtime_bound` read the files.
- [Regressions.lean](Runtime/Regressions.lean): the layered-barrier counterexample (11 against 20), the branch min-max (100, not 1), zero-duration ordering, premature consumers, the nonempty best bound.

The checker of record for whole programs is `compiler/analysis/system_sensitivity/hierarchical_runtime` (`export_hierarchy.exe --hrs generate|check`); its program coverage is checked by OCaml, not by the kernel. Paper instances: `FormalRV/Audit/<paper>/Resource/Runtime/`.
