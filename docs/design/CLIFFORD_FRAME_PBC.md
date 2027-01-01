# Clifford frames at `.qppm`

[Documentation guide](../README.md) · [QPPM to QEC passes](QPPM_TO_QEC_PASSES.md) ·
[Cat-state measurement](CAT_STATE_BLOCKS_PROPOSAL.md) · [Machine block](../../MachineSpectable.md)

The `.qppm` stage writes every Clifford gate as Pauli rotations by a quarter turn. Each of these *quarters*
consumes a `|Y+>` state and two measurements; a CNOT is three of them. In Pauli-based computation a Clifford
gate is not executed. The compiler remembers it as a *frame* and measures the later Pauli products as the
frame conjugates them. This document describes the passes that do this, the identities behind them, and how
the resource VM charges classical memory.

## The rule

A pass keeps a Clifford `F` with the invariant: the original operations so far are `F` after the emitted
operations so far.

| Original statement | Emitted statement | New frame |
|---|---|---|
| a quarter `R` on an axis `P` | nothing | `R ∘ F` |
| `measure P -> r` | `measure F†PF -> r` | `F` |
| a rotation by π/8, on axis `P` | the same rotation on axis `F†PF` | `F` |
| `frame P` | `frame F†PF` | `F` |

When `F†PF` has a minus sign, the measurement stands between two frame updates by a Pauli that anticommutes
with it. This keeps the recorded bit.

A frame that cannot be carried further is *materialized*: the pass writes quarters for it, at most as many as
it absorbed. It never drops a frame silently.

**Why this is right.** `FormalRV/Descent/Passes/FrameConjugation.lean` proves the matrix identities, for a
frame `U` and Paulis with `P U = U Q`: `measure_conj` for a recorded measurement, `rot_conj` for a rotation
and `pauli_conj` for a frame update. `reduce` states that a frame that acts on the outcome state of a
measurement as a Pauli may be replaced by that Pauli. The passes themselves are not proved in Lean. Tests
compare their output with a state vector.

## Stage 1: frames of unconditional gates

These options of `prepare_qec` rewrite the `.qppm` before it is lowered. They are off by default and are
implemented in `Pbc_frame`.

| Option | What the frame can do |
|---|---|
| `clifford-frames` | live inside one gadget body. It is materialized at the end of the body, at a call, at a loop, and where the pass cannot decide whether two operands are one qubit |
| `frame-families` | cover all trips of a loop whose trips leave commuting Cliffords on wires affine in the loop index, or be selected by an index condition or a record when the two arms of a join leave different frames |
| `frame-contracts` | leave a gadget: the gadget exports the frame it leaves, and the caller reads it through the arguments of the call |
| `frame-entries` | enter a gadget: the called gadget gets a copy conjugated by the frame, at most four copies a gadget |

Details of the last three:

- The trips of a family have disjoint wires, or every axis is Z. A read of a wire that may or may not belong
  to a family becomes a choice between three index ranges. A family is materialized as a loop. A ladder over a
  symbolic count whose trips do not commute, such as a row of CNOTs, is executed.
- A loop over a literal range whose wires are piecewise affine is split into one loop for each piece, at most
  16.
- A gadget stops exporting when a caller would have to materialize its frame, or when a recursion does not
  reach a fixed frame. A frame that a record selects does not cross a call, because the records of a call are
  private.
- With `frame-contracts` the program body drops the frame that is left after its last operation. It changes no
  record.

**Example.** From `compiler/test/qppm_to_qec/frame_families.ml`: a loop of `S` gates over a symbolic number of wires,
followed by X measurements of these wires, becomes a loop of Y measurements of the same wires. The gates are
one family, which is materialized as a loop at the end of the body.

Two operands count as distinct qubits only if their index expressions are proved different, from the
`requires` clause of the gadget among other facts.

## Stage 2: frames under records

`record-frames` takes a quarter that stands under a record guard, such as the fix-up of a `|CCZ>`
teleportation (`when m[r]: ...`), into a frame that applies when the record is 1. Later operations in the same
body are conjugated:

- If the two cases of a measurement differ only by factors on qubits that the other case leaves alone, it
  becomes one measurement with record-selected factors, such as `Z q[e]^m[r]`.
- Otherwise it becomes two guarded measurements, `when m[r]` and `when !m[r]`, with the same record.
- A sign becomes a guarded Pauli on both sides.

Calls, loops, rotations and the end of the body are boundaries where the frame is executed as it was written.
One operation can depend on at most four guarded elements.

On blocks with several logical qubits the `.qec` stage has a frame for each block that is held at run time:
`frame clifford` and `catmeasure ... via frame`, described in [Cat-state
measurement](CAT_STATE_BLOCKS_PROPOSAL.md#run-time-block-frames). It is priced by a
[premise](PREMISE_LAYER.md).

## 7. What a frame costs

A frame of Stage 1 exists only in the compiler. Its cost is the changed product, which may touch more code
blocks, and this appears in the `.qec` and `.sysprog` stages. A frame of Stage 2 has the records as its state.
The listing reads them as it reads the records of any selected factor, so the VM's rule that a record must be
ready before it is read applies, and `classical_data_bandwidth` is charged.

## 8. Which classical bits are live

The VM charges all classical state to one quantity.

- **Records.** A value is live from its write to its last read. Across a call and a loop the rule is an upper
  bound: a caller keeps the exported values of a callee from the end of the callee, and its imported values to
  the end of the callee.
- **Syndrome bits.** The same rule, up to the decode that reads them.
- **Pauli frame.** Two bits for each live qubit.
- **Decoder buffers.** For each maintained block, `decoder_window_rounds` rounds of its measurement bits.
- **Stored tables.** The input tables named by the VM's option `--stored-tables`. Other tables are taken as
  generated and are not charged.

A value that nothing in the program reads is not kept. It is counted under `records_never_read` in the report.

## 12. The classical memory check

The machine field `classical_memory` is optional ([Machine block](../../MachineSpectable.md)). With it, the VM
compares the peak of the live classical bits with the capacity and refuses a listing above it with
`CLASSICAL_MEMORY_NOT_ADMITTED`. A `spec program` may state a budget for the same quantity (`PROGRAM_BUDGET`).
A maintained block needs the machine field `decoder_window_rounds`, or the refusal is `DECODER_WINDOW`. The
report lists the parts of the peak: records, syndrome, buffers, Pauli frame and stored tables.

## How it is checked

- `compiler/test/qppm_passes/clifford_frames_tests.ml`, `frame_families.ml`, `record_frames.ml`: state-vector runs from random
  product inputs, before and after the pass, compared for every value of the records that the program reads
  later. The cases include loops of S and H gates, a ladder of CZ gates, a frame that leaves a gadget and one
  that enters it, and a `T` or `|CCZ>` injection under a Hadamard.
- `review_r5.cases` and `tail_of_a_trip.cases` in `ftq_vm/ocaml/test/cases` hold listings with their expected
  peak of classical bits.

## Limits

- The traversal of a program by these passes is tested and not proved. Only the identities are proved.
- The passes do not weigh the cost of a heavier product against the gate they save.
- A gate that `prepare_qec` fuses into one surgery, such as the Hadamards around a Toffoli, may be cheaper
  when it is fused than when it is folded into a frame.
- No statement of the `.sysprog` holds a general Clifford frame that is updated and read at run time. The
  premise `clifford_frame` stands in for one.
- A frame under a record does not leave its gadget.
