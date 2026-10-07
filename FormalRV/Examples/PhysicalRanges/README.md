# Counted physical ranges: compiler, proof, independent audit

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These four files are actual `Rules2.compile` outputs. The generator passes an explicit machine
and program contract and a physical `alloc ancilla[0,n)` QEC program. R2 supplies the return.
These four have no gadget or factory calls, so no such implementation contract is needed.

| Case | Count | Reset latency | Ancilla bandwidth | Exact peak | Exact completion |
|---|---:|---:|---:|---:|---:|
| empty | 0 | 1000 ns | 4 qubits/us | 0 qubits | 0 ns |
| single | 1 | 1000 ns | 1 qubit/us | 1 qubit | 1000 ns |
| fast | 4 | 1000 ns | 4 qubits/us | 4 qubits | 1000 ns |
| slow | 4 | 2000 ns | 2 qubits/us | 4 qubits | 2000 ns |

The whole allocation is reserved during preparation. The return is explicit and has zero duration.
For each nonempty case the bandwidth demand is `ceil(1000 * count / reset_ns)` qubits/us.
All other capacities and latencies remain explicit in each file; the programs use none of those
other services. They isolate the ancilla parameter rather than replacing the wider sensitivity suite.

`Resources.lean` reads each actual text file through the canonical resource-certificate command.
It checks machine binding, declarations, historical SSA, ownership, readiness, release, protocol,
every service capacity, and the authored program budget. `Proofs.lean` proves exact observations;
for fast and slow it also proves matching time and qubit lower bounds for all retimings of the
same mandatory instructions. The time floor does not assume a schedule is admitted; the space
floor requires a valid lifetime/resource certificate. Transformations splitting/removing a
mandatory batch are outside these lower bounds.

[SystemSites.lean](../../Compile/System/Protocol/SystemSites.lean) proves the shared raw range encoding preserves every physical key,
length, uniqueness, membership bounds and allocation/release shape for arbitrary environments.
Adjacent reserved name intervals are disjoint. Empty spans name nothing and are rejected as
reached requests. These local statements do not certify arbitrary source lowering or the OCaml
expression simplifier. Literal singleton elision is covered separately. The existing selector
proof now uses the same `RangeEncoding.keys` theorem instead of duplicating natural arithmetic.

The compiler regressions exposed and fixed empty physical encoding, reversed-range width in SSA,
and declaration bounds that omitted inclusive endpoints, workspace or bare-site allocation counts.
The later [DeclarationLoops](../DeclarationLoops/README.md) work replaces last-iteration declaration
inference with certified interval bounds. Whole-traversal and universal compiler correctness remain open.

The VM audit independently reproduces all four resource results. Negative controls reject insufficient
bandwidth/capacity, early release, missing release, a short runtime budget, mismatched counts, empty
physical operands and undersized declarations. The audit's JSON is not a Lean proof input.

`split_factory.sysprog` separately exercises the production R2 release pass on a physical input AST
whose factory has two disjoint workspace spans. It is a pass-level fixture, not a full QEC lowering
example. Its explicit factory contract declares one output, five workspace qubits, 5000 ns and zero
internal service demand. One output is prepared for 1000 ns, then the factory holds both spans until
6000 ns. The compiler returns both workspace spans and the output separately. The canonical text
certificate and VM agree on six physical qubits, despite a ten-address declaration. Removing either
workspace return fails the leak check. Reducing factory capacity with consistent headers also fails.
This regression caught a singleton-only pattern that omitted every return for multi-span workspaces.
Factory contract validity remains an explicit implementation assumption.

Reproduce from the repository root (with the OCaml switch active):

```powershell
Push-Location compiler
dune exec test/physical_ranges.exe -- --export ../FormalRV/Examples/PhysicalRanges ../FormalRV/Examples/GuardedInstrument/branching.sysprog
Pop-Location
lake build FormalRV.Examples.PhysicalRanges.Proofs FormalRV.Examples.SelectorTransport.Proofs
python -m unittest ftq_vm.test_physical_ranges
python scripts/vm_audits/audit_physical_ranges.py FormalRV/Examples/PhysicalRanges/VM_AUDIT.json
```

The shared base machine is read from the guarded example's complete machine input; the generator
overrides the normalized `request_ancilla` latency and ancilla supply explicitly for these cases.
Generated QEC text records the source program; the machine is supplied separately to R2 and recorded
in the output. Guarded resource admission is not used by any example in this directory.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.PhysicalRanges.Proofs
python -m unittest ftq_vm.test_physical_ranges
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
