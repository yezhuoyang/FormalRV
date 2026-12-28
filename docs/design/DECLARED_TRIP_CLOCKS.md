# Declared trip clocks and listing tables

[Documentation guide](../README.md) · [The resource VM: reference](../../ftq_vm/SYMBOLIC_OCAML.md) ·
[Machine fields](../../MachineSpectable.md)

The trips of a loop need not all last the same time. A synthesized rotation, for example, runs a different
gate at each position of its Clifford+T word. A `.sysprog` listing states such a loop with a *declared trip
clock*: the compiler writes how long each trip lasts, and the resource VM checks the statement and sums it
in closed form. This page defines the three constructs involved (listing tables, `step` loops, `case`), what
the VM checks, and how rotations are compiled to them.

## 1. Syntax

| Construct | Meaning |
|---|---|
| `table NAME = [n0, n1, ...]` | A constant table of natural numbers, at top level. The compiler derives it and prints the tables that the listing reads |
| `for lo <= v < hi step S ns:` | Trip `v + 1` starts `S(v)` after trip `v`. `S` is an expression in `v`, the parameters and the tables |
| `for lo <= v < hi every P ns:` | The same with a constant period |
| `case E:` with arms `n:` | The arm whose number equals `E` runs, or none |
| `(Σ w < n . body)` | The sum of `body` over `0 <= w < n`, in any time expression |

Trip `v` of a `step` loop starts at `Σ S(w)` over `lo <= w < v`, counted from the start of the loop, and the
loop lasts the sum of all its steps. Times in the body count from the start of the trip.

A table is read by `NAME[index]`. An index outside the table is refused with `TABLE_BOUNDS`, and a table
that is malformed or declared twice with `TABLE`. Listing tables hold constants that the compiler derived.
Data of the program that is known only at execution comes from `--inputs` instead ([Separate execution
inputs](../../ftq_vm/SYMBOLIC_OCAML.md#separate-execution-inputs)).

The labels of a `case` are distinct numbers. An arm may not open storage that it does not close
(`CASE_RETURNS_STORAGE`). A `case` on measured records has its own form, `case record b0, b1, ...:` ([Record
case](VM_RECORD_CASE_DRAFT.md)).

The word walk of a rotation in `FormalRV/Audit/AliceBob/AliceBob.sysprog` uses all three constructs (tables
and argument lists cut short):

```text
table synthCodenZ     = [3, 5, 7, 5, 5, 11, 21, 3, ...]
table synthCodenZStep = [40, 81775, 259325, 81775, 81775, 40, 102775, 40, ...]
table synthLennZ      = [0, 1, 1, 1, 326, 334, 328, ...]
table synthStartnZ    = [0, 0, 1, 2, 3, 329, 663, ...]

  for 0 <= rv_word < synthLennZ[e] step synthCodenZStep[rv_word + synthStartnZ[e]] ns:
    case synthCodenZ[rv_word + synthStartnZ[e]]:
      3:
        @0 ns  call synthItemZ3(w0, ...)
      5:
        @0 ns  call synthItemZ5(w0, ...)
```

## 2. What the VM checks

**Fit.** Every trip ends within its step: `S(v)` is at least the span of trip `v`. The VM compares the two
as formulas, so that a table read on both sides cancels. Where the body is a `case`, the step of each trip
is compared with the span of the arm that the trip selects. A step that is too short, or that cannot be
shown long enough, is refused with `STEP_FIT`.

**Services and storage.** Trips do not overlap, so the demand of the loop at any time is that of one trip. A
`case` is charged as the largest of its arms at each time ([Arms of a
`case`](VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md#arms-of-a-case)). A `step` loop whose number of trips varies may
not keep storage (`LOOP`).

**Regions.** Where the body is not uniform in `v`, the loop is cut into at most 256 consecutive regions, and
each region starts after the exact sum of the steps before it. A body that depends on `v % m` is walked once
per residue class. If no region walk succeeds, a loop with numeric bounds and at most 4,096 trips is walked
trip by trip, with each trip at its declared start ([regions and refusals](VM_GE2021_REFINEMENTS.md)).

**Timing bases.** A statement whose span varies with a loop index ends at a symbolic time `B`. What follows
is written at `B + c` with a constant `c >= 0`, and the VM lays it out at the upper bound of `B` plus `c`.
Statements with the same base move together, so their order, overlaps and gaps are exact. The rules are:

- `B` becomes a base only if every earlier statement has ended by `B` at every point of the region. If this
  cannot be shown, no later start may be declared from that end.
- Bases form a stack. Its last element is the frame's own clock, which starts at 0. A statement may be
  declared from an older base, for example to run beside the variable-length statement, if it ends by the
  next newer base.
- Bodies of loops, guards and `case` arms after `B` inherit the base.
- Any other start is refused with `CHAIN`: an offset that varies or is negative, or work that may run past a
  newer base.

## 3. Synthesized rotations

A small-angle rotation (`ppmrot`) keeps its symbolic depth `e` in the `.qppm` and `.qec` stages. Its meaning
is the block of the certified policy `ctPolicy` (`FormalRV/Descent/Passes/CliffordT/CliffordTPolicy.lean`):
a template up to depth 3, a kernel-checked Clifford+T word for depths 4 to 32, and nothing for depth 0 or
beyond 32, where the source accounts for the truncation error.

1. `prepare_qec --opt synth-rotations` (`compiler/lib/qppm_to_qec/rotation_synthesis.ml`) adds one *item
   gadget* `synthItem<shape><code>` for each axis shape and each kind of rotation that occurs in the words.
   An item is the ordinary template of one π/2, π/4 or π/8 rotation.
2. The staged compiler (`walk_units` in `compiler/lib/qec_to_sys/sysc_expand.ml`) turns a rotation into a
   call of `synthRot<n|p><shape>(e, wires, ...)`. This gadget walks the word in its exact order, as in the
   example above. `n` and `p` are the signs.
3. The tables hold the codes of all words in one list (`synthCode…`), and for each depth the start and
   length of its word (`synthStart…`, `synthLen…`). `declared_step` in `sysc_schedule.ml` derives
   `synthCode…Step`, the span of the item at each position.

No loop is peeled or unrolled by depth, so one gadget serves every depth. The depth tables cover 65,536
depths, padded with zeros past depth 32; a deeper request is refused by the table bound. Each position has
its own record group, sized for the widest item.

In a file with several codes the items are copied per family, and all wires of a rotation axis must lie in
one family.

**Other loops.** With `--opt trip-clocks` the scheduler also declares the exact step of any serial loop
whose trip span depends on its index, instead of giving every trip the longest span. It does so only where
the index occurs in sums, products, table reads, and quotients or remainders by a divisor free of the index,
because the VM has closed forms for these. `dyadic-clocks`, `exact-clocks` and `level-clocks` cover spans
with powers of two, by steps whose sum telescopes. `set-bits` reads the bits of a table word through a
derived table, so that a `case` on a bit has a summable span.

The earlier lowering `compiler/lib/legacy_r2` prints the same constructs with the environment variable
`FORMALRV_DECLARED_STEPS=1`.

## 4. Tests

| Test | What it covers |
|---|---|
| `ftq_vm/ocaml/test/cases/step_loop_partitions.cases` | Steps without a closed form, inner trip counts that move with the outer index, a step that is too short |
| `ftq_vm/ocaml/test/cases/residue_range_splits.cases` | Residue classes and range splits, `step` and `every`, with the figures of the loop written out |
| `ftq_vm/ocaml/test/cases/every_count_under_step.cases` | An `every` loop whose trip count moves with a `step` index |
| `ftq_vm/ocaml/test/cases/case_join.cases` | Arms charged as alternatives |
| `ftq_vm/ocaml/test/cases/execution_inputs.cases`, `modular_power.cases` | `TABLE_BOUNDS` |
| `compiler/test/declared_steps.ml`, `table_guard_release.ml` | Folding, substitution and printing of sums, steps, `case` and tables |
| `compiler/test/rotation_synthesis.ml`, `synth_multicode.ml` | Words equal to the policy's blocks at depths 0 to 40, item gadgets, several codes |
| `compiler/test/set_bits.ml`, `level_clocks.ml` | Steps that read a bits table, telescoping steps |

## 5. Closed forms in the engine

The VM evaluates spans, steps and counts as polynomials with rational coefficients over loop indices, table
reads and floors (`ftq_vm/ocaml/symsum.ml`). No sum is taken by walking trips. The engine has four stages:

1. **Table reads as terms.** A read at a symbolic index stays a term `T[index]`. Equal terms cancel in the
   fit check. Over a region a read is bounded by the exact minimum and maximum of the table on the range of
   its index.
2. **Sums.** A power of the index is summed by Faulhaber's formula. A read `T[a*v + b]` is a difference of
   two reads of the table's prefix sums taken with stride `a`. A term that depends on the summation index
   alone but has neither form, such as a table read at a table entry, is summed through a prefix-sum table
   of its own values, built once with at most 10⁶ entries (rule F7, called *Proto F7* in the code).
3. **Floors and remainders.** A floor of an affine index is constant between its jumps. The range is cut at
   the jumps, so the number of pieces is the number of jumps and not of trips. The limit is 4,096 pieces,
   and the bounds of the range must be numbers.
4. **Symbolic summaries.** The span of a gadget or loop is a formula in the enclosing indices and call
   arguments, and the enclosing loop sums it with stages 2 and 3.

A sum outside these forms is added term by term where its bounds are numbers ([sums without a closed
form](VM_GE2021_REFINEMENTS.md#f4-sums-without-a-closed-form)). Otherwise the VM cuts the loop further or
refuses it with `NONUNIFORM_LOOP`.

## Limits

- The runtime uses the exact sum of the steps. Instruction, call and loop counts of a region charge every
  trip at the largest inner trip count, so they are upper bounds.
- A step may be longer than the trip needs. The idle time is counted, and the VM does not report it.
- `symsum.ml` has no unit test of its own in the repository. Its sums are exercised through the VM cases
  above.
