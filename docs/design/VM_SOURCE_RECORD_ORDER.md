# Source records are read after they are written

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) ·
[When a record may be read](VM_RECORD_READINESS.md)

A source record cell (`source c[i]`, `source m[i]`) holds a classical bit of the source program. A measurement
or a parity stores it, and guards, frame updates and parities read it. It is ordinary memory: a cell may be
stored more than once, and a read means the last store written before it in the program. The clock of the
listing need not follow the order of the text, so a schedule can place a store after a read that needs it. The
resource VM refuses this with the two rules below.

The order meant here is the order of the listing's text, frame by frame. A frame is the program body, a gadget
body, or the body of a loop, guard or case arm. The trips of a loop are ordered by their index. The rules
cover the `source` registers only. The registers `c` and `syndrome` follow
[VM_RECORD_READINESS.md](VM_RECORD_READINESS.md), which also applies to `source` cells.

## U1: a read before every write of its cell

A read of a `source` cell is refused when both of the following are shown:

- no write listed before the read may write the cell, in any frame around the read and on any earlier trip of
  a loop;
- a write listed later writes the cell.

The refusal is `SOURCE_RECORD_UNWRITTEN`. It names the first statement that reads.

A read of a cell that no write of the program writes is admitted. The cell holds its initial value 0, and
programs use this on purpose, for example for a cell that a specification fixes to zero.

A read for which the VM can show neither is admitted and reported. The verdict field `source_record_reads`
always says what was found:

| Text of `source_record_reads` | Meaning |
|---|---|
| `checked: every read of a source record is covered by a write before it` | Every read is shown to follow a write of its cell |
| `read at their initial value: at most N bits ...` | N bits are read that no write of the program meets |
| `not shown written: at most N bits ...` | N bits are read and some write may meet them, but the VM cannot show whether it comes before |
| `not checked: the walk is a part of the program ...` | With `--statement`, `--inner` or `--root` the rest of the program may hold the writes, and U1 is not applied |

If the VM had to drop a record port (`protocol_findings.untracked_ports` above 0) in a listing that reads a
source record, it refuses with `SOURCE_RECORD_UNTRACKED`, because U1 cannot be shown.

## U2: the clock keeps the order of the text

1. **Write, then read.** A write listed before a read, in another statement of the same frame, that may meet
   the cells of the read must be complete by the first time of the read.
2. **Write, then write.** A write listed before another write that may meet the same cells must be complete
   when the second one is issued. Otherwise a read after both sees the older value. A call, loop, guard or
   case counts as issued at the start of its statement.
3. **Across the trips of a loop.** A write of trip `k` that may meet a write of trip `k + j` must be complete
   when trip `k + j` starts.

A violation is refused with `RECORD_NOT_READY`. Two addresses that differ through a gadget parameter are
assumed apart, and the assumption is checked with numbers at every call. A loop whose trips cannot be compared
by arithmetic is cut down to single trips, and with more than 4,096 trips it is refused with
`LOOP_RECORD_NOT_READY`.

## Examples

Both are fixtures of `ftq_vm/ocaml/test/fixtures`. The first is `src_read_before_store.v.sysprog`, refused by
U1 with `SOURCE_RECORD_UNWRITTEN`:

```
  @2400 ns  source c[3] -> pauli_frame_update
  when source c[3]:
    @2500 ns  X  data[0]
  @5000 ns  measure  basis=Z  data[1]  -> source c[3]
```

The second is `src_store_stale.v.sysprog`. The second parity is listed before the guard and completes at 2,650
ns, after the guard has read the cell at 2,400 ns. U2 refuses it with `RECORD_NOT_READY`:

```
  @2300 ns  c[0] -> parity  bits=1  ⊕ v < 1 . (c[0] ∧ 1)  -> source c[3]
  @2600 ns  c[0] -> parity  bits=1  ⊕ v < 1 . (c[0] ∧ 1)  -> source c[3]
  @2400 ns  source c[3] -> pauli_frame_update
  when source c[3]:
    @2500 ns  X  data[0]
```

## How U1 follows a read out of its frame

The VM summarizes loops and calls, so it does not see each read beside each write. A read whose cell no
earlier write of its own frame covers leaves the frame as a *need*. The need keeps the facts that a refusal or
a report rests on.

| Fact | Meaning |
|---|---|
| read | The cells of the need include a cell that a statement reads |
| dense | Every cell of the need is read |
| firm | No write listed before the read, in the frames the need has left, may write its cells |
| met | Some write in those frames may write its cells |
| later | Cells that a write listed later writes, where those cells are known exactly |

At program scope a need that is not met is a read of the initial value. A need that is read, dense and firm
and has a later cell is refused. Every other need is reported.

Two sides are kept apart throughout. A write *covers* a cell only when it surely writes it. A write *may meet*
a cell unless it surely does not write it. The cells between the trips of a strided loop, a store under a
guard, a store in one case arm and a store in a loop that may run no trip therefore cover nothing, and still
prevent a need from being firm or unmet.

## Why it is sound

U2 compares every pair of the frame that may meet, on ranges that contain all cells and with windows that
contain all times. Together with the rules of [VM_RECORD_READINESS.md](VM_RECORD_READINESS.md) it follows that
in an admitted listing every read of a `source` cell starts after all writes listed before it have completed,
and that these writes land in the order of the text.

U1 is weaker by choice. It refuses only what is shown exactly, and an approximation never turns into the word
`checked` or into an initial value. An admitted listing may therefore still hold a read before its write, and
it then has a nonzero count in `source_record_reads`. A reader who needs the guarantee for all reads has to
see `checked`.

The argument for a refusal is an invariant, kept by hand in the code and not proved in Lean: a need that is
read and firm holds a cell that some statement reads and that no earlier write inside the frames it has left
may write. Moving a need out of a call maps its cells and the compared writes together. Moving it out of a
loop compares it with the writes of all earlier trips. A need from a case arm or from a loop that may not run
is never firm. A pair told apart only by gadget parameters is carried along and decided at the call.

## How it is checked

`dune runtest --root ftq_vm/ocaml` runs the fixtures `src_*` (rows of `test/expected.tsv`) and the 61 cases of
`test/cases/source_record_order.cases`.

| Fixtures | Rule | Verdict |
|---|---|---|
| `src_store_guard.c`, `src_parity_members.c`, `src_strided_read_stored.c`, `src_loop_carried.c` | A store before each read | validated, `checked` |
| `src_guard_initial_value.c`, `src_parity_member_initial_value.c` | A cell that nothing writes | validated, reported at its initial value |
| `src_trip_shapes_report.c` | Stored by an earlier trip through another address shape | validated, reported as not shown written |
| `src_read_before_store.v`, `src_loop_read_before_store.v`, `src_trip_read_before_write.v`, `src_callee_read_before_call.v`, `src_gadget_guard_before_measure.v` | U1 | `SOURCE_RECORD_UNWRITTEN` |
| `src_store_after_guard.v`, `src_store_stale.v`, `src_shape_stale.v`, `src_call_store_stale.v`, `src_callee_read_stale.v`, `src_guarded_store_stale.v`, `src_loop_read_stale.v`, `src_loop_store_stale.v` | U2, write then read | `RECORD_NOT_READY` |
| `src_writes_out_of_order.v`, `src_writes_out_of_order_calls.v`, `src_trip_writes_out_of_order.v` | U2, write then write | `RECORD_NOT_READY` |

## Limits

**Reads that are only reported.** These meet a write, and the VM cannot show its order or its cells:

- a read that only a guarded store, a store in a case arm, or a store in a loop that may not run precedes;
- a read inside a case arm, or in a loop whose trip count may be smaller than charged;
- a read whose earlier writes have another address shape and are not shown apart, as in a semiclassical
  Fourier transform, where trip `u` reads cells that earlier trips stored through a call parameter;
- a parity with a mask that is not a constant;
- a read that an earlier or later write meets only for particular values of gadget parameters;
- a read near a write whose exact cells are not kept. The VM keeps at most 4,096 runs of unwritten cells per
  write, enumerates loops of at most 64 trips, carries at most 16 parameter pairs and 16 later cells per need,
  and unites needs when a frame has more than 256.

**A store that is missing.** If a compiler drops a store, the guard reads a cell that nothing writes. The VM
takes it as the initial value 0. Only the count in `source_record_reads` shows it.

**Correct listings that U2 refuses.** A call, loop or guard that stores a cell counts as storing it from its
start until its last trip ends. A listing is refused when an earlier store is still in progress at the start
of a call that stores the same cell later, or when a statement stores a cell that a loop, still running, has
already passed. The cells of a strided loop count as one range, so a store of a cell between two trips can be
refused as well.

**Cost.** Two address shapes of one register that differ through a parameter are compared pair by pair, so the
time grows with the product of the numbers of writes in the frame.
