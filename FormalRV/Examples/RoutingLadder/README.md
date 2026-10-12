# Bounded routing and reusable maintenance

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

[routing_ladder.ml](../../../compiler/lib/qec_to_sys/routing_ladder.ml) groups an ordered physical gate ladder into route requests
that fit `floor(bandwidth * route_latency_ns / 1000)` qubits. Each route precedes its own gates.
A later route can invalidate an earlier capability, so splitting a route without moving its
gates is rejected. Gate kinds, order, Pauli factors, loops and operands are preserved.
Impossible two-qubit routes and arithmetic overflow are refused.

The compiler uses this rule for extraction, surgery and encoded preparation. Fitting requests
retain their old output. The GE2021 readout's oversized request is repaired on its fixed machine.

`Resource.lean` gives complete canonical certificates for four actual compiler outputs.
Each has 28 resident data qubits and 27 controlled gates of 80 ns, all sharing data qubit 0.

| File | Routing bandwidth | Route latency | Proved time floor | Admitted completion |
| --- | ---: | ---: | ---: | ---: |
| two | 2 qubits/us | 1,000 ns | 27,000 ns | 29,160 ns |
| three | 3 qubits/us | 1,000 ns | 13,667 ns | 16,160 ns |
| ge2021 | 12 qubits/us | 1,500 ns | 2,500 ns | 5,160 ns |
| latency | 12 qubits/us | 1,000 ns | 2,500 ns | 5,160 ns |

The lower bounds cover all admitted retimings/reorderings of the declared instructions, not
all possible route decompositions. Each domain is inhabited by the compiled schedule. The
small `ge2021` case uses smaller qubit/factory capacities than the full paper component machine.

[RoutingLadder.lean](../../QParamSpecSys/Machine/RoutingLadder.lean) proves capacity, maximality, impossible-pair refusal and
local gate readiness in arbitrary unrelated route history, using the canonical resource model.
`../SharedMaintenance` checks one extraction implementation reused for active and idle blocks.

Run the resource VM on one of the four listings from the repository root, for example:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/RoutingLadder/ge2021.sysprog --json --validate-resources
```

It validates the four listings at the admitted completions of the table and 28 qubits (cases
of `ftq_vm/ocaml/test/cases/routing_ladder_controls.cases`, as the two controls that follow),
and the full GE2021 readout witness of `../GE2021Readout` at 2,871 qubits (a case of
`ftq_vm/ocaml/test/cases/system_symbolic.cases`). It refuses `ge2021` at a
routing bandwidth of 11 qubits/us (`CAPACITY_NOT_ADMITTED`). It validates `ge2021` with its
first route removed and counts the 17 gates left without a route in the report-only finding
`gate_without_route` of `protocol_findings`; that rule is one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. The common dependency/import
gate is `scripts/system_resource_audit.py`. Full readout VM admission is not its Lean certificate.

## Check this example

The local [Resource.lean](Resource.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.RoutingLadder.Resource
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
