# The qubit peak of loops whose trips overlap

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md)

The resource VM summarizes a loop instead of writing its trips out. When the trips of an `every` loop overlap
in time, the VM has to state how many qubits the loop holds at each instant. This document describes two
rules. The default rule charges a staircase of trips, each at its full peak. The option `--memory-tails`
charges each running trip only what its body still holds at its age. Both are upper bounds of the written-out
program.

The code is `memory_staircase` and the functions `tail_*` in `ftq_vm/ocaml/resource_vm.ml`. The section
numbers from 9 on are those that the code cites.

## The default rule: a staircase of trips

One region of an `every` loop has `n` trips with period `p`. A trip lasts `width`, holds at most `unit` qubits
while it runs, and leaves `kept` qubits allocated for later statements. At most `o = min(n, ⌈width/p⌉)` trips
run at once. The region is charged these steps, with times from its start:

| Step | Amount | When | How often |
|---|---|---|---|
| A trip has started | `+kept` | `j·p` | `j = 0 .. n-1` |
| A trip is running | `+(unit − kept)` | `j·p` | `j = 0 .. o-1` |
| One of the last trips has ended | `−(unit − kept)` | `min(duration, width + (n−o+k)·p)` | `k = 0 .. o-1` |

The peak of the region is `(n−1)·kept + o·unit`, the same number as for a flat box over the whole region. The
staircase matters where regions meet. The VM may cut a loop into several regions. Neighboring regions overlap
in time, and two boxes would be charged up to `2·o` trips where at most `o` run. With staircases, the last
trips of one region leave while the first trips of the next arrive.

**Why it is sound.** At a given time let `S` trips have started and `I` of them still run. They hold at most
`S·kept + I·(unit − kept)` qubits. The first kind of step has fired at least `S` times, because trips start no
earlier than charged. The number of running trips is at most the up steps of the second kind less the down
steps, because trips end no later than charged. The curve is never above the flat box, so it cannot refuse a
listing that the box admits.

The flat box is charged when the trip starts are not known exactly (a period read from a bounded table, or
trips laid after a moving start), or when a step up would not come before its step down. Above 4,096 steps of
one kind, neighboring steps are grouped at the earliest up and the latest down
(`FORMALRV_VM_STAIRCASE_GROUPS`). Trips of a `step` loop run one after another, so their charge
`(n−1)·kept + unit` needs no staircase.

A call is charged its full peak from its start until it returns. The classical memory of a loop is charged as
a flat box. Its Pauli frame part, two bits per qubit of the peak, follows the qubit peak.

## 9. The tail of a trip: the option `--memory-tails`

Many routines hold most of their qubits only at the start. A cell that requests a magic state, for example,
holds the factory workspace until the state arrives and a small register afterwards. The default rule charges
the full peak for every running trip, so a scheduler that respects it must keep the trips apart. With
`--memory-tails` (or `FORMALRV_VM_MEMORY_TAILS=1`) the VM charges a running trip what it can still hold.

The option changes the meaning of the peak, so it is a mode and not the default. The verdict then has
`memory_tails: true`, and `--require-specs` refuses the option (`MODE`). Without the option a call's memory is
counted in full until it returns, which several cases of `call_memory.cases` state as the rule.

### 9.2 What a summary records

The *tail* of a body is a list of at most eight steps (time, level), with times that increase from 0 and
levels that decrease. From the time of a step on, the body holds at most that level, for all values of its
indices and parameters. The first level is the peak. The VM computes the tail from the qubit level of the
body, by taking the largest level from each instant on. When there are more than eight steps, a step is merged
into the higher one before it, which keeps the bound.

A body whose statements start at a varying time has no tail, and is charged its peak.

### 9.3 The charge of a loop

Let `T(t) = max(kept, tail(t))`. The two kinds of steps for running trips in the table above become:

| Step | Amount | When | How often |
|---|---|---|---|
| A trip is running | `+(T(j·p) − kept)` | `j·p` | `j = 0 .. o-1` |
| One of the last trips has ended | `−(T((o−1−k)·p) − kept)` | `min(duration, width + (n−o+k)·p)` | `k = 0 .. o-1` |

The youngest trip is charged its peak, the one a period older the tail at one period, and so on. The rule
applies under the conditions of the default rule and two more: all steps up come before the first step down,
and at most 4,096 trips overlap. Otherwise the default charge stands.

**Example.** The first case of `ftq_vm/ocaml/test/cases/tail_of_a_trip.cases` has a cell that holds 110 qubits
for 3,000 ns and 10 qubits until it ends at 10,000 ns:

```
gadget cell[data: 0, ancilla: 110, c: 0, syndrome: 0](a) spans 10000 ns:
  @0 ns request_ancilla count=100 ancilla[a:a + 99]
  @0 ns request_ancilla count=10 ancilla[a + 100:a + 109]
  @3000 ns release_ancilla count=100 ancilla[a:a + 99]
  @10000 ns release_ancilla count=10 ancilla[a + 100:a + 109]
program[data: 0, ancilla: 440, c: 0, syndrome: 0]:
  for 0 <= i < 4 every 4000 ns:
    @0 ns call cell(i*110)
```

Three trips overlap. The default charge is 330 qubits. With the option it is 110 + 10 + 10 = 130, the peak of
the program with every trip written out.

### 9.4 Why it is sound

1. Trip `j` starts exactly `j·p` after the region. If the youngest trip that has started has age `x`, the trip
   that is `i` places older has age at least `i·p`.
2. A running trip of that age holds at most `tail(i·p)`, because a tail never rises. An ended trip holds at
   most `kept`.
3. With `S` trips started and `R` running, the region therefore holds at most `S·kept` plus the sum of
   `T(i·p) − kept` over `i < R`. The terms are not negative and do not increase with `i`.
4. The steps up add these terms in the order of `i`, and the steps down remove the terms of the oldest trips
   first. The number of running trips is bounded as in the default rule, so the curve stays above the sum.
5. `T` is at most `unit`, so the charge is never above the default one.

At an instant where one trip releases qubits and another starts, the order of the text decides. The
written-out trips stand in trip order, so the older trip releases first. A level that a trip passes through
during such an instant is part of its tail when it is above the level before the instant.

### 9.5 Calls, cases and nested loops

- **A call** laid at an exact time is charged the decreasing curve of its body instead of a box: the peak at
  its start, each lower level from its time on, and only the kept qubits from the end of its declared span.
  After a statement with a varying start the box stands.
- **A case** takes, at each age, the largest tail of its arms. If one arm has no tail, the case has none.
- **A nested `every` loop** lays its steps in the frame that holds it, and the tail of that frame is computed
  from them.
- **A `step` loop** is charged the peak of its body. If the VM walks it trip by trip, each trip is laid at its
  exact time with its own curve.

In this mode `classical_memory_breakdown.pauli_frame` follows the lower peak. The rest of the classical memory
charge does not change.

### Compiler side

The compiler option `memory-tails` lets the scheduler overlap trips up to the same sum
(`Sysc_schedule.memory_tails`). It computes the tails from its own schedule, and its figures may differ
slightly from those of the VM. The VM decides: a listing that overlaps more than the rule admits is refused
with `CAPACITY_NOT_ADMITTED`. A listing compiled this way can be refused by the VM without `--memory-tails`.

## How it is checked

`dune runtest --root ftq_vm/ocaml` runs both tests. Neither is a proof; the arguments above are by hand.

- `test/tail_loops.ml` generates random bodies with a fixed seed: overlapping bands of ancilla qubits, inner
  loops, and bands that a trip keeps. It writes each as a loop of calls, a loop of statements, written-out
  calls and written-out statements. The last form is exact and serves as the reference. The test fails if a
  charge is below the reference, if the option raises a charge, or if a body whose level never rises is not
  charged exactly. More seeds: `tail_loops.exe VM --seed N --count N`.
- `test/cases/tail_of_a_trip.cases` holds listings with their expected peaks, most of them beside the
  written-out form: alternatives, nested calls, guards, `step` loops, moving starts, and the classical memory.

## Limits

- Without the option, a trip is a box at its peak for its whole length, and a call a box until it returns.
- A tail never rises. A trip that starts small and grows is charged its later peak from the start.
- Qubits that a loop's trips keep and another loop releases are counted until the end of the second loop.
- The qubit-time volumes `location.qubit_ns_all` and `location.qubit_ns_block_allocations` count the kept
  qubits of all trips over the whole loop. Neither rule changes them.
