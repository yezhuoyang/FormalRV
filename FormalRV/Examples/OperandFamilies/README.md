# OperandFamilies: every operand names a declared block family

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A `.qec` program names its encoded blocks by family, here `LogicData`:

```
program[LogicData: 1, c: 0, ancilla: 0] (FiveQubit[1] LogicData):
  frame Z[LogicData[0][0]]
```

A listing has only the registers `data` and `ancilla`; the family names are gone. If the source said `LogicDat`
and the compiler took it for data, the listing would look correct and no later check could find the mistake. The
compiler therefore checks the names before the lowering
([`qec_operand_families.ml`](../../../compiler/lib/qec_admission/qec_operand_families.ml)) and refuses with
`unknown operand family`.

- A program has one data family and the family `LogicalAncilla`. Without a declaration the data family is
  `LogicData`.
- A gadget without a declaration uses the data family of the program.
- Two data families in one program are refused, because they would share the one register `data`.
- The check covers every operand: frames, merges and both arms of a conditional merge, extraction, split,
  logical measurements, rotations and surgery. It includes gadgets that are never called, guards, and loops with
  no trip.

It does not check the code type of a family, the addresses, or the lifetime of an encoded ancilla; other checks
do.

## The two programs

`frame70` and `frame190` are the program above on a `[[5,1,3]]` block, with a `.qec`, a `.machine` and a
`.sysspec` file each. The machines differ in the duration of a frame update.

| Listing | Statement | Qubits | Time |
|---|---|---:|---:|
| `frame70.sysprog` | `@0 ns  pauli_frame_update  Z data[0:4]` | 5 | 70 ns |
| `frame190.sysprog` | The same | 5 | 190 ns |

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-qec_operand_families)
dune runtest --root ftq_vm/ocaml
```

The compiler test refuses a wrong name in each kind of statement, in a loop, in a guard and in an unused gadget,
and runs the check on 100,000 statements. The cases of `ftq_vm/ocaml/test/cases/operand_families.cases` validate
both listings and refuse `frame70` on a machine with 4 qubits (`QUBIT_CAPACITY`) and with a longer frame update
(`PROGRAM_BUDGET`).

To write the files again, give the test program a scratch folder:

```sh
mkdir -p compiler/_scratch/operand-families
(cd compiler && dune exec test/qec_operand_families.exe -- _scratch/operand-families)
```

No Lean module checks the files of this folder.
