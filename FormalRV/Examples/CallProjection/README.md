# QEC call projection: compiler regression and checked resource examples

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These are actual R2 outputs with explicit machine, gadget and program specifications.
They isolate full-source-signature argument pairing, scalar substitution, administrative
syndrome positions, fresh private allocation frames and nested call service admission.

## Production bugs corrected

Previously, R2 paired scalar-only formal names with the complete source argument list.
For `reserve(FiveQubit[1] LogicData, n)` called as `reserve(LogicData, 2)`, this bound
`n` to `LogicData`; the small example failed with `unbound parameter 'LogicData'`.
[qec_call_arguments.ml](../../../compiler/lib/qec_admission/qec_call_arguments.ml) now pairs the complete signature and actual list
first, validates their full arity and family-identifier syntax, and then erases family
positions. Widths, spans and emitted scalar arguments share this projection.
Duplicate source formal names are refused, including collisions across formal roles.

The syndrome-base position previously counted family formals, even though replacement
happened in the emitted scalar-only argument list. It now counts scalar positions.
The regression checks full compiler output with an interleaved family and deliberately
incorrect source syndrome base, and confirms fresh compiler-supplied record bases.

## General rule and actual source connection

[QecCallProjection.lean](../../Compile/Admission/QecCallProjection.lean) proves nine clean declarations:
accepted projection has complete positional coverage, valid signatures are accepted,
emitted names are exactly the scalar names, uniqueness is preserved, projected binding
agrees with independent full-signature source binding, and expression substitution
preserves evaluation. The latter quantifies over every caller environment and `IdxExpr`,
including arrays/table expressions, and reuses `CallSubstitution.index_eval`.
Arguments are evaluated simultaneously in the caller environment. The administrative
position theorem relates the syndrome index to the actual emitted name list.

`SourceLink.lean` imports the saved flat and nested QEC texts and checks their complete
source bodies, the actual callee signature, universal scalar width transport for that
signature, complete emitted calls, allocation sizes and fresh physical identities.
`Controls.lean` tests mixed formal positions, truncated arity, invalid family arguments
and caller-name capture. These are argument-lowering proofs, not a quantum theorem for
arbitrary callee bodies or an executable refinement theorem for all of OCaml R2.

## Hand calculation and independent audit

The source reserves one then two physical ancillas, releases each at the end of its call,
and leaves five data qubits allocated. Each helper reserves 4 qubits/us of ancilla
preparation capacity for 500 ns. Each local qubit bound is 2; only `n = 1, 2` are used.
Those constants do not certify arbitrary `n`. The nested version calls `reserve` through
`outer`, with the child's private frame passed from its parent.

| Output | Machine ancilla bandwidth | Call starts | Finish | Peak qubits |
| --- | --- | --- | --- | --- |
| `parallel.sysprog` | 8 qubits/us | 0, 0 ns | 500 ns | 5 + 1 + 2 = 8 |
| `serial.sysprog` | 4 qubits/us | 0, 500 ns | 1000 ns | 5 + max(1, 2) = 7 |
| `nested.sysprog` | 8 qubits/us | 0, 0 ns | 500 ns | 8 |

The first two inputs are byte-identical QEC programs. The compiler changes the schedule
when the machine bandwidth changes. Parallel bodies use 6 qubits/us, but their opaque
contracts reserve 8 qubits/us. Reducing capacity to 7 must reject the existing parallel
schedule even though its expanded instruction traffic uses only 6. The VM confirms this
for both flat and nested calls. Other negative tests alias live private frames, exceed a
local count bound, or increase preparation latency beyond the certified schedule.
These are concrete feasible schedules and upper bounds, not optimality certificates.

`Parallel.lean`, `Serial.lean` and `Nested.lean` use the existing resource certificate
command to check source completion, ownership, service admission, historical SSA and
scheduled resource certificates. Separate checks bind the machine/specification input
files to the actual system text. The exact observations above are kernel checked.
This fixture intentionally does not exercise decoding/routing/factory services; those
parameters remain explicit and the service-focused examples test their nonzero use.

## Replay and scope

From `compiler`, with the repository's OCaml environment:

```text
dune runtest --build-dir _build_system_contracts
dune exec --build-dir _build_system_contracts test/qec_call_projection.exe -- ../FormalRV/Examples/CallProjection
```

From the repository root:

```text
lake build FormalRV.Examples.CallProjection.SourceLink
python -m unittest discover -s ftq_vm -p "test_*.py"
python scripts/vm_audits/audit_call_projection.py FormalRV/Examples/CallProjection/VM_AUDIT.json
```

Validation: full OCaml suite passed; all 251 VM tests passed; the Lean target and its
dependencies built successfully (3797 jobs). All new proof gates accept standard axioms
only. Fresh compilation reproduced all 12 saved source/machine/specification/system
artifacts byte for byte. `VM_AUDIT.json` records their hashes and independent VM results.

Universal QEC-to-system compiler correctness remains open. This rule does not prove
family alias/type/address compatibility, universal fresh allocation and SSA for every
lowering branch, callee quantum correctness and recursive source composition, or the
refinement of the complete OCaml executable/parser to the Lean semantics. The established
local extraction proofs and these call rules still need one general source-linked
composition theorem; successful finite resource checks cannot replace that theorem.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallProjection.Controls
python -m unittest ftq_vm.test_call_projection
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
