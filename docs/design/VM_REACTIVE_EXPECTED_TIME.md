# VM rule 4: the expected time of a reactive run

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [Code map](../codemap/README.md)

A listing is a static schedule: the block of a `when` guard is reserved in full, whether or not its guard is
taken, so the runtime of a verdict is a worst case. Papers price a correction that depends on a measurement
outcome at its expectation, for example a phase fix-up that runs half the time. Rule 4 gives an upper bound on
the expected time of a run whose controller skips a block that is not taken and starts what follows earlier.
The bound is an extra field of the verdict. It never changes the verdict itself.

## The option and the field

`--reactive-uniform "c[LO:HI], m[LO:HI], ..."`, together with `--json`, names record bands whose bits are
independent fair coins when they are written, and independent of the other records. This is a premise of the
caller, like a machine value. The VM does not check it, and prints it with the bands in the result.

The VM first computes the verdict as it does without the option. Then it runs itself once more with the bands
and the internal option `--reactive-pass T`, where `T` is the runtime of the verdict. The two runs share no
state. The second run gives the object `reactive_expected_runtime`:

| Field | Meaning |
|---|---|
| `status` | `COMPUTED`; `REFUSED` or `INCONCLUSIVE` with the code of the second run, and no bound |
| `upper_bound_ns`, `upper_bound_ns_float` | the bound: the runtime of the second run less half of what each counted guard frees, and at most `T` |
| `saving_ns` | `T` less the bound |
| `second_pass_runtime_ns` | the runtime of the second run |
| `guards_counted` | guards at cuts whose bits are numbers inside one declared band |
| `guards_at_cuts` | guards at cuts, counted or not |
| `premise`, `bands` | the premise and the bands it was given for |
| `off` | `true` when the listing declares a factory supply; nothing is then counted |

A second run that ends in any other way is a failure of the VM (`VM_FAILURE`, code `REACTIVE_PASS`), not a
verdict.

## Example

From `ftq_vm/ocaml/test/cases/reactive_time.cases`:

```text
program[data: 4, ancilla: 2, c: 2, syndrome: 0]:
  @0 ns measure basis=Z data[0] -> c[0]
  @300 ns c[0] -> decode_syndrome rounds=1
  when c[0]:
    @1000 ns H data[2]
  @2000 ns H data[3]
```

The verdict's runtime is 3000 ns. With `--reactive-uniform c[0:2]` the guard occupies [1000, 2000) and nothing
overlaps it. It is skipped with probability 1/2, and the last gate then starts 1000 ns earlier, so the bound is
2500 ns. When the last gate starts at 1500 ns it overlaps the guard, and nothing is saved.

## Which guards count

A guard counts when all of these hold.

1. **One band, written for certain.** The guard reads the parity of one record band. Every bit of the band is
   written by a statement of the guard's own frame, complete by the guard's start. That statement is not
   inside a guard, a called gadget, or an arm that a run may skip, because a bit that was not written is no
   coin. After the arguments of the calls are substituted, the bits are numbers inside one declared band.
2. **A span that is a number.** A guard whose span depends on a parameter could be shorter than it is laid,
   and would save less.
3. **A cut of its frame.** What a skip frees is the end of the block less the latest end of another span of
   the frame that starts before that end. Overlapping spans that carry a claim are not both taken, and the
   claims of one span share what it frees. Every other span that starts before the block ends has finished
   where the freed region starts, and so has every write, decode and read of a record that another statement
   issues before then.
4. **A cut of every enclosing frame.** A claim passes upward through a call, through a trip of a loop that is
   walked trip by trip, and through an `every` loop read symbolically whose trips fit its period. In the last
   case one claim covers the bits of all trips and counts once per trip. A `step` loop read symbolically and
   an arm of a `case` pass no claim.

In the second run an `every` loop is walked trip by trip when its bounds are numbers, it has at most 4,096
trips, it stands at a fixed time, and no trip is longer than the period. If any check refuses that walk, the
loop is read symbolically. A loop whose period is charged at its upper end is always read symbolically and
passes no claim. A frame with slack or an inexact end passes none either.

## Why the bound holds

**One cut.** Let the block `W` occupy [s, e) in a schedule that fits, with every other span ending by `s` or
starting at `e` or later. Drop `W` and move everything that starts at `e` or later earlier by Δ = e − s. The
result fits and ends Δ earlier. Before `s` nothing has moved. From `s` on, what is active at an instant τ was
active at τ + Δ in the original schedule. So every sum over an instant (qubits, gates, decoders, bandwidths,
maintenance) is at most a sum that was already checked. A qubit held across `W` is live at τ exactly when it
was live at τ + Δ. Orders are kept: a record written before `s` is complete by `s`, and the controller knows at
`s` whether `W` is skipped.

**Overlaps.** If other spans overlap `W`, let `M` be the latest end of those that start before `e`. The same
argument with the shift e − M is valid, because what does not move has ended by `M` and what moves starts at
`M` or later. This is the amount in condition 3.

**Several guards.** The counted cuts are disjoint. After one is skipped, what follows moves rigidly, so the
later ones are still cuts with the same Δ. For every pattern of outcomes the run therefore ends at most at the
worst-case time less the sum of Δ over the skipped guards.

**Expectation.** The parity of independent fair coins is a fair coin, so a counted guard is skipped with
probability 1/2. The expectation of a sum needs only the probability of each term: two guards may read the
same bit. A guard that does not count stays reserved, which only makes the bound larger. The
field gives no tail probability, because guards that share bits are not independent.

**Factory supply.** The slots of a [factory
supply](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md#rule-2-the-factory-supply) stand at fixed times. A request that
moves earlier could find no finished state, so a listing with a supply contract gets no saving.

## How it is checked

| Test | What it covers |
|---|---|
| `ftq_vm/ocaml/test/cases/reactive_time.cases` | cuts, overlaps, undeclared bands, serial and overlapping calls, trips walked one by one and symbolically |
| `ftq_vm/ocaml/test/cases/review_r5.cases` | the option leaves the verdict unchanged, charged periods, a writer that may not run, open spans and records of siblings |
| `ftq_vm/ocaml/test/cases/review_r5b.cases` | a write after the guard's read, writers inside arms and loops that may be skipped |

The compiler option `guard-cuts` ([QEC_TO_SYS_PASSES.md](QEC_TO_SYS_PASSES.md)) schedules a guard on one band
so that nothing of its unit overlaps it. The worst case can only become longer. Its test is
`compiler/test/qec_to_sys/guard_cuts.ml`.

## Limits

- The argument above has no Lean proof.
- The premise is not checked. Under a fault model an outcome can be biased, and the bound does not charge for
  that.
- The bound is for one controller: it skips a block and moves what follows by the cut. A controller that also
  starts work inside gaps that are not cuts can be faster.
- Guards on several records, guards inside loops with overlapping trips, and calls read for a range of
  arguments that is wider than the values that occur are charged at the worst case.
