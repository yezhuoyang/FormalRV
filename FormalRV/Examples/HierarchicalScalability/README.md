# Hierarchical proof scalability

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

## Compiler change and independent execution

Previously the compact scheduler required a symbolic loop bound. A literal bound selected the
expanding analysis even for an otherwise identical rectangular loop. Literal bounds now use the
same compact path: schedule the closed leaf once, retain the call, and derive enclosing periods.
Compiler controls cover zero dimensions, one billion literal iterations, and nested literal
counts whose product is one billion. Each output remains under 4,000 bytes.

Counter-dependent footprints and triangular loops still need suitable parametric summaries.
At this entry point their original schedules are retained; a known count no longer licenses
unrolling them. Retaining a schedule is not admission or a promise that its authored budget fits.
The old bounded-loop regression now explicitly expects this retained structure and its 400 ns
completion, instead of the former expanded 200 ns schedule.

The two local `.sysprog` files are actual compiler test outputs with literal dimensions 2 and 3.
They retain both loops and the named gadget, and declare machine, gadget and program specs.

| Output | Routing capacity | VM completion | VM peak | Written lower time |
| --- | ---: | ---: | ---: | ---: |
| `literal_fast.sysprog` | 4 qubits/us | 7,200 ns | 4 qubits | 6,000 ns |
| `literal_slow.sysprog` | 2 qubits/us | 12,000 ns | 4 qubits | 12,000 ns |

The resource VM validates both literal text variants at the completion and peak of the table.

## Repeating the audit

Build the compiler tests `nested_compact_routing`,
`compact_routing` and `resource_schedule` under `compiler/_build_resource_review`.
From the repository root, run the resource VM's tests and the VM on a literal listing:

```sh
dune runtest --root ftq_vm/ocaml
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/HierarchicalScalability/literal_fast.sysprog --json --validate-resources
```

The resource VM's cases for the families reused here are
[`nested_compact_routing.cases`](../../../ftq_vm/ocaml/test/cases/nested_compact_routing.cases),
[`compact_guarded_frames.cases`](../../../ftq_vm/ocaml/test/cases/compact_guarded_frames.cases),
[`machine_parameters.cases`](../../../ftq_vm/ocaml/test/cases/machine_parameters.cases) and
[`compact_boundary_memory.cases`](../../../ftq_vm/ocaml/test/cases/compact_boundary_memory.cases).
They include every machine parameter, variable-size bandwidth requests and explicit workspace
release. The resource VM validates the listing that uses borrowed qubits during a callee's
internal idle gap and counts nothing in `protocol_findings` (case
`test_unused_internal_time_does_not_release_borrowed_qubits`); whole-call exclusion is one of
the rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Remaining integration work

General scheduling and
interface inference inside compound callers/callees can still traverse concrete iterations or
distinct argument tuples. Replace those analyses with parameterized contracts and preserve
source, protocol, SSA, return-ownership and service obligations at each boundary. A saved local
memory proof alone is insufficient. Complete paper certificates remain 0/3.

The previously failing `scheduled_extraction` regression now passes: output syndrome summaries
let two opaque extraction calls use the expected 17,400 ns schedule. Parent response checks
consume the local readiness summaries. `../DecoderPorts` contains nested
machine-sensitive examples.

## Check this example

No Lean module checks the files of this folder.

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
