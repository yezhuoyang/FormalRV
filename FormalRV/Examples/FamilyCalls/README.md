# Family admission and a source-linked frame call

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

A family argument carries register identity: `LogicalAncilla` cannot silently become `LogicData`.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.

This closes a specific unsafe R2 boundary: family arguments were erased after checking
only that they were identifiers. `touch(LogicalAncilla)` could therefore disappear into
the same scalar-only system call as `touch(LogicData)`, even though `touch` accesses data.
The compiler now uses the stricter identity projection.

## What is checked

[qec_call_arguments.ml](../../../compiler/lib/qec_admission/qec_call_arguments.ml) now performs one structural family-admission pass
before lowering. It checks declaration uniqueness, family code names against the actual
selected QEC code, complete call arity, identity family bindings, and caller visibility.
It visits both sides of sequences, all loop/guard bodies, and every declared gadget.
It does not execute a witness or expand called bodies. This includes empty loops and
unused gadget declarations. Nonidentity family bindings fail with an explicit diagnostic:
the current system calling convention has no family relocation argument.

[QecFamilyScope.lean](../../Compile/Admission/QecFamilyScope.lean) gives the corresponding general reference rules.
Its twelve clean proof gates establish identity-binding soundness/completeness,
compatibility with the existing scalar substitution theorem, declaration code/name
guarantees, and soundness/completeness of the structural call walk. The independent
`Occurs` relation identifies source call occurrences under arbitrary loop bounds and
guards. Whole-file theorems cover the program and every declared gadget.

The existing extraction certification command now emits and checks `qec_family_scope`
alongside its source, quantum, resource, ownership, protocol and SSA certificates. The
saved flat and nested allocation-call examples also pass this structural gate.

## Real compiler outputs and local quantum proofs

Both saved QEC files declare a five-qubit code and call `touch(LogicData)`. The gadget
performs logical Z on block zero through a Pauli-frame update. The compiler emits one
system call with its private-frame argument and one physical Z frame over data[0:4].
All machine, gadget and program specifications are explicit inputs.

| Output | Frame-update latency | Final time | Peak physical qubits |
| --- | --- | --- | --- |
| `frame30.sysprog` | 30 ns | 30 ns | 5 |
| `frame90.sysprog` | 90 ns | 90 ns | 5 |

The QEC inputs are byte-identical, and only `pauli_frame_update_ns` differs between
machines. The resource specifications change accordingly.

The controls deliberately distinguish resource and quantum correctness. Changing the
actual system Z frame to X still passes the VM resource audit, with the same time and
qubit usage.

## Repeatable validation

From `compiler`, using the repository's OCaml environment:

```text
dune runtest --build-dir _build_system_contracts
dune exec --build-dir _build_system_contracts test/qec_family_scope.exe -- ../FormalRV/Examples/FamilyCalls
```

From the repository root:

```text
python3 -m unittest discover -s ftq_vm -p "test_*.py"
dune runtest --root ftq_vm/ocaml
```

The OCaml regression includes nine rejection cases and a 100,000-call structural walk.
The VM suite includes three new tests (254 total).

Validation on 2026-09-10: the complete OCaml test suite and all 254 VM tests passed.
The existing signed, sequence and nested extraction regression targets also checked the
new family gate, including the Steane and differing-bandwidth cases. All eight frame-call
source/machine/specification/system artifacts reproduced byte for byte from the compiler.

## Remaining compiler-correctness boundary

Family admission is not full family typing: extent bounds, arbitrary family aliases,
and source-to-physical address relocation remain separate obligations. Nonidentity
family calls are now refused rather than miscompiled. Those remain required before claiming universal R2 correctness.

</details>
