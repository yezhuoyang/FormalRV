# Several codes in one program: layouts, transfer and correlated streaming

[Documentation guide](../README.md) · [Code phases and cold storage](YOKED_COLD_STORAGE_PROPOSAL.md) ·
[Cat-state measurement](CAT_STATE_BLOCKS_PROPOSAL.md) ·
[Examples](../../compiler/examples/multicode/README.md)

A `.qppm` program names logical wires and Pauli products; it does not say which code holds a wire. A layout
file gives each range of wires a stabilizer code, so that one program can use, for example, a dense memory
code and a surface-code processor. The layout is an input of the compilation. It adds no statement to `.qppm`,
and the `.qec` stage that comes out names a code for each family of blocks.

## The layout file

One line for each family (`compiler/examples/multicode/transfer.layout`):

```text
Memory steane d=3 wires=[0,2)
Processor surface d=5 wires=[2,3)
```

The full form of a line is `FAMILY CODE d=D wires=[LO,HI) [per=N] [lane=L slot=S] [stream-to=T]`.

| Field | Meaning |
|---|---|
| `FAMILY` | the name of the block family in the `.qec` stage |
| `CODE d=D` | a code of the registry, or one that the program or `--codes-from` declares, at distance `D` |
| `wires=[LO,HI)` | the logical wires; an endpoint is an integer or an expression over the program's parameters |
| `per=N` | the wires that one block holds, if fewer than the `k` logical qubits of the code |
| `lane=L slot=S` | the family shares the blocks of `L`, its wires starting at logical qubit `S` of each block |
| `stream-to=T` | the scratch family of the [streaming pass](YOKED_COLD_STORAGE_PROPOSAL.md#p4-streaming) |

The file is given to `prepare_qec --layout FILE` or to `qppmc qec --layout FILE`. Later stages need no layout
file: the `.qec` text declares each code and each family with its code. The code that `--code` selects is
still the code of the encoded ancillas.

With symbolic endpoints, the conditions that make the ranges nonempty and ordered are written as obligations
into the notes of the stage, and the facts of a gadget's `requires` line are used to decide in which family a
wire lies.

## What is refused

`Code_layout` (`compiler/lib/qec_admission/code_layout.ml`) refuses a layout, with a message that starts with
`layout:`, in these cases:

- the ranges are not contiguous from zero, ordered and disjoint, or a literal range is empty;
- the last endpoint differs from the logical width of the program;
- an endpoint names something that is not a declared parameter;
- a family name is repeated or reserved, or one code name stands for two different codes;
- the families of one lane have different codes, or share logical qubits;
- a wire expression crosses a family boundary, or no single family can be established for it. A value that the
  program chooses at run time cannot select a code; a bounded loop index can, if its whole range lies in one
  family.

The lowering adds two conditions. A gadget whose wires shift with the call must be placed in one family for
all its calls. When its calls lie in several families, `clone_by_family.ml` copies the gadget, one copy
`g__F1`, `g__F2` for each family; a call that no copy can serve is refused. The option `batch` ([joint
measurement batches](SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md#addition-b-joint-measurement-batches)) is
refused together with a layout.

## A measurement across two codes

A Pauli product with factors in two families lowers to the canonical merge with `base=operand_codes`: each
factor uses the checks and the logical representative of its own code. The number of rounds is the largest
number of rounds among the codes of the operands (`Qec_families.rounds`). The checks of a parent block are
counted once, also when several factors lie in that block.

The merge measures the right parity. It is not by itself a fault-tolerant connection between two codes: the
canonical construction has one surgery ancilla, and the choice of the largest distance as the number of rounds
is not a distance theorem. For lifted-product blocks, the options `surgery-windows` and `lp-windows` give a
construction with ancilla checks and a certificate; see [CANONICAL_LP_SURGERY.md](CANONICAL_LP_SURGERY.md).

## Transfer using existing PPM

A logical state moves between two codes with ordinary measurements and Pauli frames.
`Ppm_transfer.move_and_reset` (`compiler/lib/qppm_passes/ppm_transfer.mli`) builds the sequence;
`compiler/examples/multicode/transfer.qppm` writes it out for source wire 0 and destination wire 2:

```text
  measure Z data[2] -> c[0]
  when c[0]:
    frame X data[2]
  measure X data[0] X data[2] -> c[1]
  measure Z data[0] -> c[2]
  when c[1]:
    frame Z data[2]
  when c[2]:
    frame X data[2]
  when c[2]:
    frame X data[0]
```

The first measurement and its frame set the destination to logical zero. The joint X measurement and the Z
measurement of the source then teleport the state, and the frames correct it. The source ends in logical zero.

- The state and its entanglement with other systems move to the destination. The previous state of the
  destination is lost.
- Other logical qubits in both blocks are unchanged.
- Three fresh records are used.
- Both blocks must already hold encoded states. The sequence is a logical reset inside a code space, not the
  preparation of a block from bare qubits.
- The layout does not change: later statements must name the destination wire.

## Correlated logical streaming

A lookup reads its address only in the Z basis. For such a use the state does not have to move: a Z-correlated
copy is enough.

| Function of `Ppm_transfer` | Sequence | Effect | Records |
|---|---|---|---|
| `split_z` | measure X on the destination and correct with Z; measure ZZ and correct with X | `\|b> -> \|b,b>` | 2 |
| `erase_z_branch` | measure X on the destination, correct both wires with Z | removes the copy, leaves the destination in `\|+>` | 1 |

The copy is correlated, not independent: this is an isometry on the Z basis and not a cloning operation.
`erase_z_branch` undoes `split_z` on the subspace with ZZ = +1. An operation between the two that keeps this
subspace, such as a phase on the copy or a lookup controlled by it, acts on the source as if it had read the
source itself. On an arbitrary state of two wires the erasure is not an inverse. The example is
`compiler/examples/multicode/streaming.qppm`.

The pass `stream-z` inserts these sequences by itself, and has Lean theorems; see
[Streaming](YOKED_COLD_STORAGE_PROPOSAL.md#p4-streaming).

## Why the compiled program is right

The chain of Lean passes covers a program with several families. `LayoutM.compile_sound_frontPasses`
(`FormalRV/Compile/Passes/EndToEnd/EndToEndPassesM.lean`) states that the `.qec` program, run on an encoded
state, implements the `.qppm` source, over a table that gives each data family its own code. The table is
`FamTable` in `FormalRV/Compile/Passes/FamilyTable.lean`. The theorem assumes that every operand lies in the
family that the layout chose (`InFamilies`), and that the operands and records are in range (`LeavesOK`,
`QOK`, `FanOK`). `compile_soundM_multiPad` is the form for blocks whose unused logical qubits are held in
`|0>` (`per=N`), and `compile_sound_certifiedM` the form in which the codes come with certificates. The copies
per family are proved in `FormalRV/Compile/Passes/ClonePass.lean`.

These are theorems about the passes as written in Lean. A stage that the OCaml compiler writes with a layout
is not validated against them: the exporter that writes a Lean proof for a stage refuses a layout, and
`prepare_qec` writes the note `multi-family layout: L4/L5 Lean proof pending, not verified end to end` into
the stage's report. The transfer and streaming sequences in `Ppm_transfer` are checked by tests.

## How it is checked

| Test in `compiler/test` | What it checks |
|---|---|
| `multicode_layout.ml` | the layout reader and its refusals, compiled stages of the examples, symbolic ranges, copies per family |
| `transfer_protocol.ml` | the transfer and streaming sequences through all stages, and invalid interfaces |
| `surgery_semantics.ml` | the compiled physical circuit of a small merge, transfer or split as a quantum channel, with every operand entangled with a reference qubit; a circuit with a correction left out must fail |
| `qec_protocol_capabilities.ml` | what the `.qec` language accepts and refuses for merges, splits and extractions |
| `multicode_sys.ml` | a `.qec` stage with several codes in the staged compiler to `.sysprog` |

`dune test` in `compiler/` runs them with the other tests. The
[examples](../../compiler/examples/multicode/README.md) give the commands that compile a two-code program to
`.sysprog` and run it in the resource VM.

## Limits

- Wires do not change their code during a program. A program that moves a state names both wires.
- The compiler does not choose the layout and does not insert transfers, except for the reads that `stream-z`
  handles.
- A surgery that connects two different codes with its own ancilla graph and bridge cannot be derived from the
  two check matrices alone. The compiler has such a construction only for lifted-product codes. The canonical
  merge measures the ideal parity and claims no distance.
- `split` in `.qec` closes a merge and returns its operands. It does not deform a code and does not create a
  block.
- A block is prepared from bare qubits only for the ancilla states that the `.qec` language has. The data
  blocks of the program are encoded from the start.
- Positions of patches and routing between them belong to the machine, not to the layout; see
  [MachineSpectable.md](../../MachineSpectable.md).
