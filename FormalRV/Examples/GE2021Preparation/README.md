# GE2021Preparation: preparing one distance-27 block

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

`input.qec` allocates one distance-27 surface code block and prepares its logical `|Y+⟩` state:

```
alloc LogicalAncilla[0,1)
prepare |Y+> -> LogicalAncilla[0,1)
```

These are the first two steps of the gadget in [GE2021Masked](../GE2021Masked/README.md). The compiled program
runs an encoding circuit, 27 rounds of extraction and nine decodes, and then releases the block. The machine
routes 12 qubits/us, and a route takes 1,500 ns.

| Quantity in `input.sysprog` | Value |
|---|---:|
| Instructions | 166,868 |
| Peak | 1,457 qubits |
| Completion | 9,813,580 ns |
| Stated lower bound on the time | 9,743,500 ns |
| Stated lower bound on the qubits | 729 |

## The lower bounds by hand

**Qubits.** At the end all 729 qubits of the block are released together, so they are all in use at that time.

**Time.** Routing is the bottleneck. A round checks 52 pairs and 676 groups of four qubits. Together with the
check ancilla, a route carries three or five qubits in 1,500 ns, which reserves 2 or 4 qubits/us. So a round has
52 × 2 + 676 × 4 = 2,808 units. The encoding circuit of the listing has 1,066 two-qubit gates, each with a route
of 2 units. Every unit lasts 1,500 ns:

```
(27 × 2808 + 1066 × 2) × 1500 / 12 = 9,743,500 ns
```

This holds for the listing, not for every program that prepares the state. The source does not fix the encoding
circuit. Any circuit must route a two-qubit gate to each of the 729 qubits, because each lies in a check of
weight two or more. That gives the bound in [`input.sysspec`](input.sysspec):

```
(27 × 2808 + 729) × 1500 / 12 = 9,568,125 ns
```

The current compiler refuses this input, because it needs contracts for the extraction gadgets. The listing was
compiled without them and has no gadgets. [GE2021PreparationShared](../GE2021PreparationShared/README.md)
compiles the same source with contracts.

## Three small programs

| Program | What it shows | Peak | Completion |
|---|---|---:|---:|
| `budget` | A budget of one qubit | 1 qubit | 1,320 ns |
| `chunk_linear` | 65 requests one after the other | 65 qubits | 26,000 ns |
| `chunk_overlap` | The last request overlaps the one before | 65 qubits | 26,000 ns |

- **`budget`** prepares three ancillas, each with a reset of 400 ns and an `H` of 40 ns. The program may use one
  qubit, so the scheduler must run them in sequence, although the machine has 20 million qubits: 3 × 440 = 1,320
  ns.
- **`chunk_linear`** requests one ancilla every 400 ns, 65 × 400 = 26,000 ns in total. One qubit in 400 ns is
  2.5 qubits/us, and the VM rounds up to 3.
- **`chunk_overlap`** starts the last request at 25,400 ns instead of 25,600 ns, before the previous one ends.
  This needs 6 qubits/us. Both `chunk` files are written by hand.

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/input.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/budget.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/chunk_linear.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/chunk_overlap.sysprog --json --validate-resources
dune runtest --root ftq_vm/ocaml
```

The first four commands print the peaks and times above. The resource VM does not check the stated lower bounds.
The cases in
[`ge2021_preparation_controls.cases`](../../../ftq_vm/ocaml/test/cases/ge2021_preparation_controls.cases) cover
the three small programs and refuse both `chunk` programs with an ancilla bandwidth of one unit less
(`CAPACITY_NOT_ADMITTED`). No test case runs `input.sysprog`; the first command does.
