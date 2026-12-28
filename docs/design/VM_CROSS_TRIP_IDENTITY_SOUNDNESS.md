# How the resource VM repeats a summary

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [Values known only by their
bounds](VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md) · [Record readiness](VM_RECORD_READINESS.md) · [Peak
staircase](VM_PEAK_STAIRCASE.md)

The resource VM walks a loop body or a gadget body once and keeps a summary: its time, peak qubits and
services as numbers, and the qubits and record cells it touches as address expressions (its *ports*). It
then uses the summary for the other trips of the loop and for other calls. This document gives the
conditions under which that is allowed: allocation identities must differ between trips, a summary moved to
new arguments must be the one a new walk would give, alternatives must close their own storage, and record
ports may only be widened. Where a condition is not shown, the VM does not guess: it walks smaller regions,
down to single trips, or refuses. The code is in [`resource_vm.ml`](../../ftq_vm/ocaml/resource_vm.ml).

## Allocation identities across trips

An allocated ancilla address is an identity: it is never allocated twice, also after its release. So an
identity allocated on one trip must differ from every identity that another trip allocates, borrows or
consumes, whatever the times.

A *band* is the hull of the sites of one trip that have the same register, the same other symbols and the
same coefficient `k` of the loop index: on trip `i` it covers `k*i + [a, b)`, of width `w = b - a`. The
function `repeat_ports` first compares each band with itself: if `|k| < b - a`, two trips meet and the loop
is refused (`LOOP_PRIVATE_ALIAS`). It then compares every two bands of one register of which at least one is
allocated. With `d(i, j) = k2*j - k1*i + (a2 - a1)`, band 1 on trip `i` and band 2 on trip `j` are apart
exactly when `d >= w1` or `d <= -w2`. The tests, in order:

| Case | Test | Kind |
|---|---|---|
| Same other symbols | the interval of `d` over all trips lies outside `(-w2, w1)` | sufficient |
| Same other symbols, `k1 = k2` | the integers `t = j - i`, `0 < \|t\| < trips`, that bring the bands together, by division | exact for the bands |
| Same other symbols, `k1 != k2`, at most 65,536 trips | for each trip `i`, the interval of trips `j != i` that meet it | exact for the bands |
| Same other symbols, `k1 != k2`, more trips | no value congruent to `a2 - a1` modulo `gcd(k1, k2)` lies in `(-w2, w1)` | sufficient |
| Other symbols differ | the hulls of the two bands over the whole loop are apart | sufficient |
| Other symbols differ through a gadget parameter | assumed, and checked where the parameter has a value | deferred |

A pair that is not shown apart is not refused at this place, because two bands can meet where no two sites
do. The VM asks the loops whose indices are in question to split. A single trip is a statement of the
enclosing frame, whose checker compares its identities as it does for written-out statements
(`DOUBLE_ALLOCATION`, `SSA_REALLOCATION`).

**Why this is sound.** Take an identity A allocated on trip `i` and a site B touched on trip `j != i`. Each
lies in its band. If the bands are the same, `|k| >= b - a` keeps the two trips apart. If they differ, the
pair was shown apart for every `i != j` and every value of the other symbols, or an obligation was recorded,
or the loop was not kept as one region. Two sites of the same trip are compared by the frame checker of that
trip. An inner loop and a callee reach the enclosing frame as hulls, which only adds addresses.

Example: a loop over `k` whose trips allocate `ancilla[2*k]` and `ancilla[3*k + 1]` is refused for three
trips (`SSA_REALLOCATION`), since trip 1 allocates `ancilla[4]` through the second address and trip 2
through the first.

Two trips that overlap in time may share a borrowed qubit only when they use it at disjoint times
(`LOOP_BORROW_OVERLAP`). That comparison is made in the same function.

## Reuse of a gadget summary

| Reuse | When | Why the summary holds |
|---|---|---|
| Same call | The gadget, its arguments and the ranges of the symbols in them are equal | It is the key of the cache; [VM_NEUTRAL_CACHE.md](VM_NEUTRAL_CACHE.md) covers what a cache may forget |
| Whole range | The callee was walked for the whole range of a loop index, and the call is in a region of it | Every check held for every index in the larger range |
| Parameter | The callee was walked with formals as symbols that stand for every value | Checks that depend on the value are recorded and made at each call |
| Translation | The callee is one flat list of statements, and only addresses depend on its formals | The sites move with the formals; everything else is constant |

### Walks with parameters

A formal that occurs only inside operand or table brackets, and in arguments of calls that treat it the same
way, can be walked as a symbol over `[0, 2^128]`. A check that cannot hold for every value becomes an
obligation of the summary: a register bound, a table extent, or that two address ranges are apart. When a
call gives the symbols their values, the VM substitutes them and checks the obligations. If one fails, the
summary is not used and the callee is walked at the actual arguments, which then decides. A formal that
needs a value during the walk (a count that is not affine, a table index) is kept at the value of the caller
and the walk is made again with the rest. The choice of formals therefore affects speed only.

The compiler prints "wires `x` and `y` differ" as `1 - (1 - (x - y + (y - x)))`, where a subtraction does
not go below zero. In a walk with parameters this expression has the value 1 under the obligation that `x`
and `y` differ.

### Reuse by translation

A gadget with no loop, guard or call, whose span does not mention a formal and whose formals occur only as
operand offsets (`reg[f + c]`, `reg[f + a:f + b]`), has the same times, services, peaks and counts at all
arguments. The summary of its first call serves as a template: at another call each port site moves by the
change of the formal that placed it. The template does not say which formal placed a site. The VM infers it
from the *region* of a formal, the hull of its offsets in one register, and the inference is exact only
under these conditions (`offset_shape`, `translate_template`):

1. No register that holds a formal's region also holds an operand that no formal places (a literal address,
   a global, the index of a parity family), and no formal places a `source` record cell. Otherwise the
   gadget is never reused by translation.
2. At the first call the regions of different formals are apart. Otherwise two sites could have been merged
   into one.
3. The template carries no recorded obligation other than register bounds and parameter ranges.
4. At the new call the regions respect the register bounds and are apart from each other.

By 1 and 2 a port site lies in the region of exactly one formal and holds sites of that formal only. Its
shift by `new argument - first argument` gives the sites a walk at the new arguments produces, and merging
of sites commutes with a common shift. A gadget that fails a condition is walked at that call. A listing
that uses the Pauli-frame table does not use translation at all. `FORMALRV_VM_NO_REUSE=1` turns translation
off and must not change a verdict.

## Arms of a `case`

The arms that the selector can take are exclusive. Three rules bound them:

- **Joined arms.** Each arm is walked as a closed frame and the summaries are united: maxima of time, peaks
  and services, all ports present. An arm that keeps, returns or consumes storage is refused
  (`CASE_RETURNS_STORAGE`). The times of an arm's ports are relative to the start of the `case`. The span of
  the join is that of the arms that do something; an arm that runs nothing holds nothing and does not move
  the start.
- **One arm in place.** When every other arm that can be taken is a bare `skip`, the arm with a body is
  walked in place, as if taken. A `skip` runs nothing, so the arm bounds both alternatives at every instant,
  and its peak is not held over its whole span. Its storage is checked first, by a walk as a closed frame.
- **Arm per trip.** A `case` that is the only statement of a `step` loop's body, with a selector that has an
  exact value at each trip, keeps its arms apart, and each trip is checked against the arm it selects.

## Record ports

A frame's reads, writes and decodes of record cells leave it as ports: cells with a time or a time window.
The checks of the enclosing frame and of other trips are made on them
([VM_RECORD_READINESS.md](VM_RECORD_READINESS.md)). Two widenings keep a summary small:

- A group of more than 4,096 pieces of one register and address shape becomes at most 16 intervals: pieces
  that touch are united, then the smallest gaps are closed.
- A read whose cells the same frame has written leaves as a coarse port, again at most 16 intervals for each
  register and shape, with the window from its first to its last read. It must leave, because another trip
  or an enclosing statement may write the cell between the write and the read.

An interval holds every cell of its pieces and the widest window of their times. A wider port can only add a
refusal.

## Operators without a closed form

A power with a varying exponent, and a quotient or remainder with a varying divisor, have no closed form
over a loop region. The VM refuses them as not affine in the symbols of the exponent or divisor. The loop
that owns such a symbol then splits its range until the operand is fixed, and a walk with parameters keeps
that formal at the caller's value. Example: `loop_power_selector.c.sysprog`, a selector
`(t + 1) % 2^(k + 1)` under a loop over `k`.

## Tests

`dune runtest --root ftq_vm/ocaml` covers:

| Test | Subject |
|---|---|
| `wires_differ.ml` | Random gadgets on two wires, against their calls written out |
| `call_record_frames_apart.{c,v}.sysprog` | Record ports as intervals: two frames far apart validate, a real late write is refused |
| `loop_case_skip_arm.c`, `loop_case_skip_arm_overlap.c` | The span of a `case` with a `skip` arm |
| `loop_power_selector.{c,v}`, `loop_power_selector_formal.c` | Operators without a closed form |
| `cases/bounded_table_inputs.cases` | Arms walked in place that would release the storage of the enclosing frame |
| `cases/case_join.cases`, `cases/case_arm_reuse.cases` | Joined arms and kept summaries of arms |
| `cases/param_refusals_under_loops.cases` | Walks with parameters under loops |

The Python campaign [`ftq_vm/differential`](VM_DIFFERENTIAL_CAMPAIGN.md) holds one listing for each way this
comparison can go wrong: a non-affine argument, two strides, and a fixed site inside a formal's region
(generator `known_bugs`).

## Limits

- The argument above is not proved in Lean. It rests on tests and on the comments of `resource_vm.ml`.
- Bands are hulls, so some correct listings are refused. A loop that allocates `ancilla[k]` and
  `ancilla[k + 200]` on each trip is refused with `LOOP_PRIVATE_ALIAS`, because the hull of the two is wider
  than the stride. Two inner loops whose bands interleave in the enclosing frame (`4*j` and `4*j + 2`) are
  refused with `DOUBLE_ALLOCATION`.
- Record ports have the same property: a cell inside an interval that an enclosing statement rewrites is
  refused, also when no statement of the callee reads it.
