# FamilyExtent: a gadget may not need more blocks than its caller has

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A gadget declares how many code blocks it needs, and the number may depend on its arguments:

```
gadget touchSized[LogicData: 3, c: 0, ancilla: 0](FiveQubit[n] LogicData, n):
  frame Z[LogicData[n - 1][0]]

program[LogicData: 3, c: 0, ancilla: 0] (FiveQubit[3] LogicData):
  touchSized(LogicData, 2)
```

The compiler puts the arguments into the declaration, which gives 2 blocks, and compares this with the 3 blocks
of the caller. A gadget may use fewer blocks than there are. The comparison is symbolic and holds for every
value of the parameters. If the compiler cannot decide it, it refuses the call and names the family and both
sizes, even if the call would have been correct. Calls under guards, in loops without iterations and in gadgets
that are never called are checked too.

## The result by hand

The call updates block `n - 1 = 1`, the physical qubits 5 to 9. The program holds all three blocks of five
qubits.

| Output | Frame update | Qubits | Completion |
| --- | --- | --- | --- |
| `extent80.sysprog` | 80 ns | 3 × 5 = 15 | 80 ns |
| `extent140.sysprog` | 140 ns | 3 × 5 = 15 | 140 ns |

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/family_extent
dune exec test/qec_family_extent.exe -- _scratch/family_extent
```

- [`family_extent.cases`](../../../ftq_vm/ocaml/test/cases/family_extent.cases) validates the table. It refuses
  a frame update that takes longer than the call (`CALL_SPAN`), and the argument 4, whose qubits 15 to 19 do not
  exist (`REGISTER_BOUNDS`).
- [`qec_family_extent.ml`](../../../compiler/test/qec_family_extent.ml) compares all 81 pairs of sizes from 0 to
  8, tests symbolic and nested sizes and five wrong programs, and writes the eight files into the scratch
  folder, equal to the stored ones.

The size of a family does not show that the gadget stays inside it: a gadget that declares zero blocks and uses
block 0 needs a separate check of its addresses. Which family a call may pass is the subject of
[FamilyCalls](../FamilyCalls/README.md).
