# When a record may be read

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) ·
[Source records](VM_SOURCE_RECORD_ORDER.md) · [Frame table](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

A record bit has to be written before anything reads it, and decoded before anything uses its value. The
resource VM checks this on the printed times of a `.sysprog` listing. It does not write loops out, so it has
to compare whole groups of reads with whole groups of writes. This document states how the groups are
compared, why the comparison misses no early read, and which correct listings it refuses.

The code is `check_records` (one frame) and `repeat_record_check` (the trips of a loop) in
`ftq_vm/ocaml/resource_vm.ml`. Its comments call this rule "fix R".

## The rule

A *producer* of a bit is an operation that writes it. For a read of the value (a parity, a frame update, a
guard) a decode of the bit is a producer too. The input of a decode needs the write only.

1. **A read carries a window.** Every group of reads is held as bits, first time, last time. A statement's own
   read has one time. The window of a loop runs from the first read of the first trip to the last read of the
   last trip. Calls, guards, case arms and pieces of a split loop pass the window on.
2. **In one frame.** A frame is the program body, a gadget body, or the body of a loop, guard or case arm. A
   producer in another statement of the frame counts for a read when it is issued at or before the read's last
   time. It must then be complete by the read's first time. A producer issued after the last time cannot be
   what the read means, so it is ignored.
3. **Between the trips of a loop, earlier trip first.** Trip `k + j` must not read a bit that trip `k` is
   still producing.
4. **Between the trips of a loop, later trip first.** Trip `k` must not read a bit that trip `k + j` is
   producing, when trip `k + j` has started by the last time of the read and has not completed the bit by its
   first time.

For rules 3 and 4 the VM decides which bits meet as follows.

| Addresses of the read and of the producer | Decision |
|---|---|
| The same shape and the same stride per trip | Integer arithmetic on the trip distance `j` |
| Different, and the difference holds a gadget parameter | The two ranges are assumed apart. The assumption is recorded and checked with numbers at every use of the gadget's summary |
| Different otherwise, ranges over the whole loop shown apart | They do not meet |
| Different otherwise, not shown apart | Not proved |

Where rule 3 is not proved, the loop is refused. Where rule 4 is not proved, the loop is cut in halves, down
to single trips if needed. Single trips are separate statements of the enclosing frame, and rule 2 compares
them at their own times. A real conflict is refused there, and a false alarm disappears. A `step` loop that
one of these refusals stops is walked once more trip by trip, with numbers for its index, before the refusal
stands.

| Refusal | Meaning |
|---|---|
| `RECORD_NOT_READY` | A bit is read before a write of it completes |
| `RECORD_UNDECODED` | A value is read before a decode of the bit completes |
| `LOOP_RECORD_NOT_READY` | Two trips of one loop conflict, or a loop of more than 4,096 trips would have to be cut |

## Example

From `ftq_vm/ocaml/test/cases/record_windows.cases` (`c02_rec_write_hull_short_last`; measurements, decodes
and gates take 100 ns on its machine):

```
  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @100 ns  c[0] -> decode_syndrome  rounds=1
  for 0 <= k < 2 step (300 - 190*k) ns:
    @200 ns  measure  basis=Z  data[1]  -> c[1]
    for 0 <= j < 1 - k step 100 ns:
      @300 ns  H  data[0]
  when c[1]:
    @520 ns  H  data[2]
```

Trip 1 starts at 300 ns and measures `c[1]` at 500 ns. The guard reads `c[1]` at 520 ns, before that
measurement completes, so the listing is refused with `RECORD_NOT_READY`. The case `c02w_written` holds the
same program with the loop written out, and it is refused with the same code.

## Why it is sound

The claim is: if the written-out program has a read that starts before a producer it depends on completes, the
listing is refused. The argument is by hand; there is no Lean proof of the OCaml checker.

- A window contains the time of every read it stands for, and a range of bits contains every bit read. A
  producer that conflicts with one read of the group is therefore issued by the last time of the group and is
  not complete by its first time, and rule 2 refuses it.
- A read stays visible to every enclosing frame, also when a write of its own frame already covers it. A
  producer further out that rewrites the bit between that write and the read is therefore still compared.
- Nothing in trip `k + j` is issued before that trip starts. Taking the start of the trip as the issue time
  can add conflicts and cannot hide one.
- An assumption that two ranges are apart is never dropped. Where it fails, the summary is not used and the
  gadget is walked with its numbers.

## Guards and cases

The bits of a guard are read from the start of its body until the first operation that the body surely runs. A
body that begins with a `case` runs that operation as late as the latest of its arms. If a run may skip every
arm, no first operation is known, and the read lasts until the end of the body. The same window holds for the
selector of a [`case record`](VM_RECORD_CASE_DRAFT.md).

## Statements whose start varies

A statement may be printed at a time that depends on a loop index, for example after an inner loop whose
length varies. The VM then keeps a *base*: later statements of the frame are laid at an upper bound of the
base plus their constant offset ([DECLARED_TRIP_CLOCKS.md](DECLARED_TRIP_CLOCKS.md)). Inside the frame all
statements move together, so their order and gaps are exact. Seen from outside, a statement can run earlier
than it is laid.

What leaves such a frame is therefore widened by the *slack*, the laid position of the base less a lower bound
of its real position. The start of every record read, record write, qubit use, table update and streamed
decode window moves earlier by the slack. The lower bound is the larger of two values:

- the interval bound of the base over the ranges of the indices;
- the start of the statement that first moved the base.

The second value is a bound because times, steps, spans and table values are natural numbers, the first move
starts at an exact time, and every later base is the end of a statement that starts at or after the newest
base. It keeps a later use from being widened to before the loop it follows. The cases `i28_*` of
`record_windows.cases` hold a program, its written-out form, and an overlap of 1 ns, for this bound.

## Step loops: where the last trip is placed

A loop `for ... step S(v) ns` starts trip `v` when the steps before it end, and the operations of the trip lie
at their printed offsets from that start. The first operation may lie some time after the start, for example
when a leading loop of guards runs no trip.

**Times that leave the loop.** The last trip of a region (a piece of the loop, or the whole loop) starts at
the latest at `horizon - shortest`. Here `horizon` is the sum of the steps of the region and `shortest` the
least step in it. The end of every record write, decode, read window, qubit use and frame table update of the
region is computed from this start. A region of one trip has its exact times. The start is an upper bound
because the steps before the last trip sum to the horizon less the last step.

**Length of a region that is not the last.** The next region begins at its own first operation. A region whose
horizon is a number is therefore laid as long as its last operation needs,
`min(horizon, horizon - shortest + width)`, where `width` is the length of the body from its first operation.
Laid to its full horizon it would overlap the next region by the time before the first operation, and the
services of both would be added. The last region keeps the horizon, because the loop lasts the sum of its
steps.

The compiler keeps the enclosing step long enough for this (`ledger_lead` in
`compiler/lib/qec_to_sys/schedule/footprints.ml`). A listing whose enclosing step is too short is refused with
`STEP_FIT`.

| Fixture in `ftq_vm/ocaml/test/fixtures` | Shows | Verdict |
|---|---|---|
| `step_lead_read.c.sysprog` | The next trip reads the record at the moment it is complete | `RESOURCE_VALIDATED` |
| `step_lead_read_late.v.sysprog` | The record is complete 1 ns too late | `RECORD_NOT_READY` |
| `step_lead_tail.c.sysprog` | The enclosing step leaves room for the first operation of the last trip | `RESOURCE_VALIDATED` |
| `step_lead_tail_unpadded.v.sysprog` | The enclosing step leaves no such room | `STEP_FIT` |

**Steps read from a bounded table.** A step may read an input table of which only the bounds are declared. The
VM then tries every combination of the table values that the step uses, at most 64. For each, all operations
of a trip must lie within the shortest step that a trip with operations can have, counted from the start of
the trip. Otherwise the loop is refused with `STEP_FIT`, so no two trips overlap. A trip that runs nothing is
left out of this comparison. The trips are laid at the longest steps, and what leaves the loop is lowered to
the shortest ones. A step that needs more than 64 combinations is refused with `NONUNIFORM_LOOP`.

## How it is checked

`dune runtest --root ftq_vm/ocaml` runs all of these.

- `test/cases/record_windows.cases`: loops, guards, calls, bounded steps and moving bases, most of them beside
  the same program written out, with the verdict of each form.
- `test/cases/nested_readout.cases` and `test/cases/frame_table.cases`: `LOOP_RECORD_NOT_READY`.
- `test/expected.tsv`: the rows `call_record_frames_apart.*` and `step_lead_*`.

`python3 -m ftq_vm.differential.campaign --vm VM --generator records --count N --seed S --out DIR` generates
random loops, writes them out, and compares the verdicts of a VM binary on the two forms. It is a test, not a
proof.

## Limits

The rule refuses some correct listings:

- A read window is one interval for all its bits. A loop that reads bit `k` in trip `k` is refused beside a
  statement that rewrites bit 1 after trip 1 has read it but before the loop ends.
- A range of bits has no holes. A loop that reads every second bit is refused beside a write, inside the
  window, of a bit in between, unless the VM can show the two apart.
- A producer inside a trip counts as issued when the first operation of the trip starts. A trip that reads a
  bit before a later trip, already started, measures it is refused.
- A loop of more than 4,096 trips that would have to be cut is refused.

The rule does not ask for a write to exist. A read of a `c` or `syndrome` bit that nothing writes is admitted
and counted in `protocol_findings.read_unwritten`. For the `source` registers,
[VM_SOURCE_RECORD_ORDER.md](VM_SOURCE_RECORD_ORDER.md) has the rule for such reads. Whether a read sees the
right one of several writes is the rule of record order (`RECORD_REWRITTEN`), described in
[SYMBOLIC_OCAML.md](../../ftq_vm/SYMBOLIC_OCAML.md).
