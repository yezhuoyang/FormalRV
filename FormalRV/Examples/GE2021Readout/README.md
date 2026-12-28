# GE2021Readout: reading out three distance-27 blocks

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

`readout` is a gadget of the [GE2021](../../Audit/GidneyEkera2021/README.md) program. It measures the logical Z
of one block after the other by lattice surgery. The code is the distance-27 surface code with 729 physical
qubits per block, and the witness `bits=1, gSep=1, pieceLen=1, pBase=0, wBase=0, numMults=0, cb=0, dataBlocks=3`
gives three blocks. The RSA-2048 program is far larger.

For each block, the gadget prepares 55 surgery ancillas, runs 27 rounds of extraction on the block and 27 on
each of the two idle blocks, and decodes.

## The peak by hand

The three blocks take 3 × 729 = 2,187 qubits, the surgery 55, and one round of extraction at most 629:

```math
Q_{\max}=2187+55+629=2871.
```

The gadget reserves its own 55 + 629 = 684 qubits until it returns.

## The time by hand

A round takes 353,800 ns. Decoding the 27 × 728 = 19,656 syndrome bits of a block takes 102,375 ns for the
transfer at 192 bits/us and 12,000 ns for the decoder. An idle block runs its rounds in nine batches of three,
each followed by a decode of 12,000 ns.

| Step for one block | Time |
|---|---:|
| Prepare the surgery | 267,840 ns |
| 27 rounds on the active block | 9,552,600 ns |
| Three windows for idle blocks, each 9 × (3 × 353,800 + 12,000) = 9,660,600 ns | 28,981,800 ns |
| Decode the syndrome | 114,375 ns |
| Decode the surgery and measure the last ancilla | 12,700 ns |
| Sum | 38,929,315 ns |

One of the three windows stays empty, because the active block needs none; the schedule reserves it all the
same.

| Quantity | Value |
|---|---:|
| Peak | 2,871 qubits |
| Return of the call, 3 × 38,929,315 ns | 116,787,945 ns |
| End of the last operation | 107,127,345 ns |
| Lower bound from routing | 85,536,000 ns |

The last operation ends one empty window before the call returns. The program makes 3 × 27 × 3 = 243 calls of
the extraction gadget.

For the lower bound, add bandwidth × time over all routes. A round has 52 routes of 2 qubits/us and 676 of 4
qubits/us, and the surgery 27 groups of routes with 12, 8, 2 and 2 qubits/us for each block. Every route takes
1,500 ns and the machine has 12 qubits/us:

```
(243 × (52 × 2 + 676 × 4) + 3 × 27 × (12 + 8 + 2 + 2)) × 1500 / 12 = 85,536,000 ns
```

The bound holds for every schedule of the same operations. It does not show that this schedule is the best one.

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/readout.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/open_round_control.sysprog --json --validate-resources
dune runtest --root ftq_vm/ocaml
```

The first command prints 2,871 qubits and, as the bound on the time, 116,787,945 ns. The VM does not check the
lower bound. The test cases are in
[`system_symbolic.cases`](../../../ftq_vm/ocaml/test/cases/system_symbolic.cases) (`ge2021_readout_component`)
and [`ge2021_readout_controls.cases`](../../../ftq_vm/ocaml/test/cases/ge2021_readout_controls.cases):

- One readout of one block (`pieceLen=0, dataBlocks=1`) takes 729 + 684 = 1,413 qubits and 9,947,515 ns.
- The contract reserves no factory, but 96 gates, 12 decoders, 192 bits/us classical, 12 qubits/us routing and
  20 qubits/us ancilla bandwidth. A machine with one unit less of any of these, or with 2,870 qubits, is refused
  (`CAPACITY_NOT_ADMITTED`).
- A route that takes 1,501 ns is refused (`QUBIT_BUSY`), because a gate would start before it ends.

`open_round_control.sysprog` is a small program for the rule that a decode must wait for its records. Two calls
of 40 ns measure the same data qubit, and one decode of 17 ns reads both results at 80 ns: 2 qubits and 97 ns. A
decode that starts at 75 ns is refused (`RECORD_NOT_READY`), because the second measurement ends at 76 ns.

**What the resource VM does not check.** A decode of the wrong syndrome addresses, or a missing decode, passes
and is only counted in `protocol_findings`. Two overlapping calls on one data qubit pass without a finding if
their gates do not overlap and the machine has room for both.
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md) lists these
rules.

[CONTRACT.md](CONTRACT.md) states the contract of the call in full. The listing has no `resource_interface`
clauses yet. The checks say nothing about the errors of a real decoder or about the logical result.
[CallBoundary](../CallBoundary/README.md) and [CallCompletion](../CallCompletion/README.md) show the rules for
calls on small programs.
