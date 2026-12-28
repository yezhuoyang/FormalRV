# Values the resource VM knows only by their bounds

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [Execution
inputs](../../ftq_vm/SYMBOLIC_OCAML.md#separate-execution-inputs) · [Declared trip
clocks](DECLARED_TRIP_CLOCKS.md)

A lookup table of a paper-scale program has 10⁸ to 10¹² entries. The resource VM accepts an explicit table
of at most one million entries, so such a table enters a run as `T=bound[extent, lower, upper]`: every table
of that extent whose entries lie between the two bounds. The listing still reads `T` in loops, and the VM
must charge the loop without knowing the entry. The same happens to a call argument that has an exact value
on each trip of a loop but is not affine in the loop index, such as `a*2^w % N`. This document states where
such a value may stand, what is charged for it, and why the result is an upper bound for every value within
the bounds. The code is in [`resource_vm.ml`](../../ftq_vm/ocaml/resource_vm.ml).

## Where a bounded table may be read

| Place of the read | What the VM does |
|---|---|
| Trip count of a loop | Charges the upper end of the count's interval |
| `step` of a loop | Checks that each trip fits its own step, then charges the largest step |
| Selector of a `case` | Charges the arms whose labels lie in the selector's interval, as alternatives |
| Loop period (`every`), time stamp, address, allocation count, loop lower bound | Refuses, `NONUNIFORM_LOOP` |

The interval of an expression is found by interval arithmetic: a table read gives `[lower, upper]`, and each
operator maps intervals to an interval that holds every value (`range_eval_z`). Every index that may be read
must lie within the declared extent.

## Trip counts

A loop whose trip count lies in `[0, h]` is charged `h` trips. The trips that run are a prefix of the
charged trips and start at the same times, so charging the rest adds time, qubits and services and removes
nothing. The body must close its storage: a trip that may not run cannot hand an allocation to the enclosing
frame or consume one of it (`GUARD_RETURNS_STORAGE`).

A bit test such as `for 0 <= g < T[i]/2^b%2` has the interval `[0, 1]`: the bit is charged as set. If the
listing writes the clear case as a second loop (`< 1 - T[i]/2^b%2`), both loops are charged.

## Steps read from a table

A `step` loop starts trip `v + 1` a time `S(v)` after trip `v`. If `S` reads a bounded table, charging the
largest step is sound only when no trip outlasts its own step. The VM therefore

1. finds the parts of the step that read the table and take at most 64 values each, with at most 64
   combinations in all (more: `NONUNIFORM_LOOP`);
2. fixes these parts to one combination at a time and walks the body under it, so that a trip count that
   reads the same table entry has the value the step has;
3. refuses with `STEP_FIT` when a trip can run longer than the step of the same combination, or when the
   events of all combinations together span more than the shortest step of a trip that runs something.

The loop is then charged with the largest step as its period. A real trip can start earlier than the charged
one, so the qubit uses and record reads of the loop are taken from a lower bound of their start to their
charged end.

Example (`r4_fan` in [`record_windows.cases`](../../ftq_vm/ocaml/test/cases/record_windows.cases)):

```
program[data: 4, ancilla: 2, c: 8, syndrome: 0]:
  for 0 <= k < 4 step 50*(T[k]%2) ns:
    for 0 <= g < T[k]%2 every 50 ns:
      @1000 ns  pauli_frame_update  Z data[0]
    for 0 <= e < 1 - T[k]%2 every 0 ns:
      skip
```

With `T=bound[4,0,1]` and `pauli_frame_update_ns: 50 ns` the listing is `RESOURCE_VALIDATED` with a runtime
bound of 1,200 ns: four updates after the first 1,000 ns. If the inner count reads another table `U`
(`r4_fan_other_bit`) a trip whose step is 0 may run an update, and the listing is refused with `STEP_FIT`.

## Selectors

A `case` whose selector reads a bounded table charges every arm whose label the selector can take. The arms
are exclusive, so the charge is their maximum. When only one arm can be taken, or every other arm is a bare
`skip`, the arm is walked in place as if taken; it must close its own storage (`CASE_RETURNS_STORAGE`),
because in a run that skips it the enclosing frame keeps what the arm would have released.

## Call arguments that are not affine

A call argument such as `a*2^w%N` under a loop over `w` is replaced by a symbol with the interval of its
values, and the callee is walked once. The symbol may decide a `0/1` loop or a `case` of the callee, which
are charged as above. It may not reach anything else that leaves the callee.

The reason is the comparison of trips. The symbol is one value inside a call and another value on the next
trip. The enclosing loop compares the addresses of two trips by shifting them by the coefficient of its own
index, and would take the symbol as equal on both. With `for 0 <= k < 3 every 1200 ns: call g(2^k%3, k)` and
a callee that allocates `ancilla[m + q]`, trips 1 and 2 both allocate `ancilla[3]`, and the shifted form
hides it.

After the walk the VM therefore looks for the symbol in everything the summary exports: qubit sites and
their time windows, record reads, writes and decodes, classical-memory cells, deferred obligations, the
exact span and the case selector. If it is there, or if the callee needed an exact value, the call is not
kept. The loop that owns the argument is cut, down to single trips if needed, and the argument is a number.

## Call arguments that read a table

A call argument `T[i]` under a loop over `i` normally cuts the loop to single trips, because the callee is
walked at the exact entry. With `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1` it is treated as the argument above: one
symbol with the least and greatest entry reached (or the bounds of a bounded table) and one walk of the
callee. The option is off by default and is recorded in the verdict's `provenance`.

- The argument's table indices must be affine in loop indices of the current region. An argument with
  `tablemax` or a sum is not taken.
- The call is kept under the same condition: nothing the summary exports mentions the symbol.
- Otherwise the call is declined and the loop is cut as without the option.

A figure obtained this way is an upper bound over all table values in the listed ranges, also when the table
was supplied entry by entry.

## What the verdict reports

| Field | Content |
|---|---|
| `universally_bounded_tables` | Each bounded table: name, extent, bounds |
| `bounded_table_envelope` | Each read charged at its upper end: table, line, use (`loop trip count` or `loop step ns`), interval, how often |
| `abstracted_table_arguments` | With the option: table, line, argument, index range, value range, calls charged |
| `table_arguments_declined` | With the option: the calls that were declined, and the reason |

The last three fields are present only when they are not empty. A trip count whose interval is `[0, 1]` is
not listed in `bounded_table_envelope`.

## Tests

`dune runtest --root ftq_vm/ocaml` runs these case files (`ftq_vm/ocaml/test/cases`):

- `bounded_table_inputs.cases`: a loop guarded by a table bit, with the bounded table against each of its 32
  explicit tables; the places that refuse; the arms of a `case` that would release storage.
- `record_windows.cases`: steps read from a bounded table, each beside listings written out at one table.
- `abstract_case.cases`: arguments known by their interval, among them the size of RSA-2048.

The trip comparison example is the first case of the generator `known_bugs` in
[`ftq_vm/differential`](../../ftq_vm/differential/generators.py).

## Limits

- The charge can exceed every real table: both arms of a bit test are charged, and so is the largest count.
- `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1` has no case of its own in the test suite. `vm_equiv` runs it as one of
  its configurations (`actual_abs`), which compares two builds of the VM and not the option against exact
  walks.
- `table_arguments_declined` is part of a successful verdict only; a refusal does not print it.
- The bounds of a table are an input. The VM does not check that a table-generation formula stays within
  them. Counts of set bits can be given by a [certificate](VM_TABLE_CERT_DRAFT.md).
