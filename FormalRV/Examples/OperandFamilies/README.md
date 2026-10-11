# Source operand families

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

This regression fixes a reproduced R2 miscompilation: the QEC statement
`frame Z[LogicDat[0][0]]`, with only `LogicData` declared, used to emit
`pauli_frame_update Z data[0:4]`. The target alone was resource-feasible. The old
source family checker visited call arguments but skipped statement operands, and
the lowering dispatch treated every non-`LogicalAncilla` name as data.
The reproduction is saved in `compiler/_scratch/resource-review/operand-family-baseline.log`.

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

`Compile.QecOperandFamilies` proves soundness and completeness of the structural
operand walk, unique declared data-family resolution, and agreement of admitted
families with the production register dispatch. Its results quantify over every
syntactic occurrence, including unreachable ones. The extraction certificate commands
now emit a `qec_operand_families` proof gate for the reflected source file.

`Controls.lean` proves that the old call/scalar checks accept the misspelled operand,
and that the new check refuses it. It covers hidden bodies, unused gadgets, explicit
aliases, alias replacement, ambiguous data declarations and distinct ancilla roles.

`Frame70.lean` and `Frame190.lean` reflect the actual QEC texts, prove operand
admission, check the supplied machine/program specs, reuse the existing direct-frame
quantum theorem and certify the complete emitted programs. Each uses five physical
qubits; execution times are 70 ns and 190 ns, set by the respective frame latency.
No gadget is declared in these two leaf programs, so there is no gadget contract to add.

The resource VM validates both programs (70 ns and 190 ns, 5 qubits) and refuses insufficient
qubit capacity (`QUBIT_CAPACITY`) and an increased frame latency (`PROGRAM_BUDGET`); these are
cases of `ftq_vm/ocaml/test/cases/operand_families.cases`. It cannot reconstruct an erased QEC family typo; this is
why the independent source admission proof is necessary.

Reproduce the fixtures with the `qec_operand_families` OCaml test executable, passing
this directory as its output argument. Run `dune runtest --root ftq_vm/ocaml` for
the VM cases, and build `FormalRV.Examples.OperandFamilies.Controls` for
the Lean examples. The complete OCaml suite and 268 VM tests pass at this checkpoint.

This is an operand-family admission theorem, not universal QEC-to-SysProg quantum
refinement. Extraction-address/seam bindings, numerical address bounds, arbitrary
family relocation, every SSA allocator template and whole-program quantum composition
remain separate obligations. The OCaml/Lean correspondence is tested here, not asserted
as a formal theorem about the OCaml runtime.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.OperandFamilies.Controls
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
