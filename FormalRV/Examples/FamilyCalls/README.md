# FamilyCalls: a gadget gets the register that it names

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

In QEC code a gadget takes numbers and *families*, the arrays of code blocks it works on:

```
gadget touch[LogicData: 1, c: 0, ancilla: 0](FiveQubit[1] LogicData):
  frame Z[LogicData[0][0]]

program[LogicData: 1, c: 0, ancilla: 0] (FiveQubit[1] LogicData):
  touch(LogicData)
```

A call in a `.sysprog` listing has no argument for a family: the compiled `touch` always works on `data`. A call
`touch(LogicalAncilla)` would therefore silently change the data. The compiler accepts a call only if each
family is passed under its own name, is visible to the caller and has the code of the program. It checks every
call and every gadget, also calls in loops without iterations, under guards and in gadgets that are never
called, and it does not expand the calls.

## The result by hand

The logical Z of the five-qubit code acts on all five qubits, so the call becomes one frame update on
`data[0:4]`. The two programs have the same `.qec` source; their machines differ only in
`pauli_frame_update_ns`.

| Output | Frame update | Completion | Peak |
| --- | --- | --- | --- |
| `frame30.sysprog` | 30 ns | 30 ns | 5 qubits |
| `frame90.sysprog` | 90 ns | 90 ns | 5 qubits |

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/family_calls
dune exec test/qec_family_scope.exe -- _scratch/family_calls
```

- [`family_calls.cases`](../../../ftq_vm/ocaml/test/cases/family_calls.cases) validates the table and refuses a
  slower machine with the old call contract (`CALL_SPAN`). A listing with an X frame in place of the Z frame
  passes with the same figures: a resource check does not show that the operation is the right one.
- [`qec_family_scope.ml`](../../../compiler/test/qec_family_scope.ml) tests nine wrong programs and a program
  with 100,000 calls, and writes the eight files into the scratch folder, equal to the stored ones.
- [QecFamilyScope.lean](../../Compile/Admission/QecFamilyScope.lean) proves the rules: which arguments are
  accepted (`identity_iff`), and that the check reaches every call of a program (`checkCalls_sound`,
  `checkCalls_complete`). It is a model of
  [`qec_call_arguments.ml`](../../../compiler/lib/qec_admission/qec_call_arguments.ml), not a proof about the
  OCaml code.

The number of blocks in a family is the subject of [FamilyExtent](../FamilyExtent/README.md).
