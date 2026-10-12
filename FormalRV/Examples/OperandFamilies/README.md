# Source operand families

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

This regression fixes a reproduced R2 miscompilation: the QEC statement
`frame Z[LogicDat[0][0]]`, with only `LogicData` declared, used to emit
`pauli_frame_update Z data[0:4]`. The target alone was resource-feasible. The old
source family checker visited call arguments but skipped statement operands, and
the lowering dispatch treated every non-`LogicalAncilla` name as data.

[qec_operand_families.ml](../../../compiler/lib/qec_admission/qec_operand_families.ml) now runs at the original QEC AST boundary,
before lowering. It checks factors in frames, conditional frames, both conditional
merge alternatives, merges, merge batches, extraction parents, split yields,
logical measurements and rotations. It visits unused gadgets, guards and zero-trip
loops without expanding calls. A 100,000-statement regression checks traversal scale.

Each unit has one data-register role and one encoded-ancilla role. One explicitly
declared data-family name replaces the inherited name; multiple declarations are
refused because the current system ABI has no distinct placement for them. With no
data-family formal, a gadget inherits the program's data name. Legacy root AST
headers with no family formal retain the canonical `LogicData` default.
`LogicalAncilla` remains a distinct register role; its actual availability still
requires the allocation/lifetime proof. Family code types and call boundaries are
checked separately by the existing family admission rule.

Each program uses five physical
qubits; execution times are 70 ns and 190 ns, set by the respective frame latency.
No gadget is declared in these two leaf programs, so there is no gadget contract to add.

The resource VM validates both programs (70 ns and 190 ns, 5 qubits) and refuses insufficient
qubit capacity (`QUBIT_CAPACITY`) and an increased frame latency (`PROGRAM_BUDGET`); these are
cases of `ftq_vm/ocaml/test/cases/operand_families.cases`. It cannot reconstruct an erased QEC family typo.

Reproduce the fixtures with the `qec_operand_families` OCaml test executable, passing
this directory as its output argument. Run `dune runtest --root ftq_vm/ocaml` for
the VM cases. The complete OCaml suite and 268 VM tests pass at this checkpoint.

This is not universal QEC-to-SysProg quantum
refinement. Extraction-address/seam bindings, numerical address bounds, arbitrary
family relocation, every SSA allocator template and whole-program quantum composition
remain separate obligations.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
