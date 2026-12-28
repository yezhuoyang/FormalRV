# How the resource VM keeps the charge of a loop tight

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [How the VM repeats a
summary](VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md) · [Declared trip clocks](DECLARED_TRIP_CLOCKS.md) · [Peak
staircase](VM_PEAK_STAIRCASE.md)

The resource VM charges a loop from one walk of its body. A simple charge, "every overlapping trip at its
peak for the whole loop", is an upper bound, but at paper scale it can exceed a capacity that the real
schedule respects. This document lists the rules that make the charge of time, services and allocation
tighter, with the reason why each stays an upper bound. The rules came from the listing of Gidney and Ekerå
2021 and hold for every listing. The comments of [`resource_vm.ml`](../../ftq_vm/ocaml/resource_vm.ml) use
the same numbers F1 to F7.

| Rule | What it bounds | Function |
|---|---|---|
| Service window | Services of a call or a trip, held only while some are used | `sweep`, `absorb` |
| F1 | Services of a loop region, by the trips in flight at each instant | `staircase` |
| F2 | A truncated subtraction in a span or a time | `monus_partition` |
| F3 | Load of maintenance and factory contracts | `maintenance_contracts` |
| F4 | A sum without a closed form | `seval` |
| F5 | The span of a call, compared with its contract | `domain_max` |
| F6 | Ownership refusals that come from a symbolic region | `walk_frame` |
| F7 | A sum over a table read at a table entry | `Symsum.sum` |
| Gap base | A start that varies with the loop index | `walk_frame` |

## Service windows

Each summary records the window `[b0, b1)` that holds every nonzero service reservation, relative to its
start. A caller holds the services only inside this window. An `every` loop with period `p` multiplies them
by the least of the trip count, the number of trips in flight, and `ceil((b1 - b0)/p)`.

This is sound because the trips are copies shifted by the period, and outside its window a trip reserves
nothing. Statements after one of varying length are laid at upper bounds of their times. The end of the
window is therefore an upper bound, and its start is taken no later than the first such statement. A printed
contract is held over its declared `service_window`, or over the whole declared span without one ([generated
contracts](SYSPROG_GENERATED_CONTRACTS.md)).

One window covers all six services. A gate that runs through the whole trip therefore holds the routing
reservation for the whole trip as well.

## F1. Service staircase

A loop is often split into regions of trips, for example where a quotient in an address changes. Each region
runs into the next, and two flat charges would add at the seam although the trips of one region end while
those of the other begin.

Let a region have `n` trips with period `p > 0`, the service window `[c0, c1)` for each trip, and at most
`o` trips that reserve at once. Instead of `o` times the services `U` of a trip over the whole window
`[w0, w1)` of the region, the VM charges

- `+U` at `c0 + j*p` for `j = 0 .. o-1`, and
- `-U` at `min(w1, c1 + (n-o+k)*p)` for `k = 0 .. o-1`,

both clipped to `[w0, w1)`.

**Why it is sound.** Let `A(t)` be the trips whose window has opened by time `t`, and `D(t)` the down-steps
passed. At most `min(A(t), o)` trips reserve at once, the number of up-steps passed. If down-step `k` has
passed, every trip up to `n - o + k` has closed its window. So at most `min(A(t), o) - D(t)` trips reserve,
which is the height of the staircase. The staircase never exceeds the flat charge, so it adds no refusal.

The flat charge stands when a condition fails (`p = 0`, `o = 1`, or an up-step that does not precede its
down-step). Above 4,096 steps, neighbors are grouped at the earliest up and the latest down
(`FORMALRV_VM_STAIRCASE_GROUPS`; the value 1 gives the flat charge). The same construction for qubits, with
the storage a trip retains, is in [VM_PEAK_STAIRCASE.md](VM_PEAK_STAIRCASE.md).

## F2. Truncated subtraction

Subtraction of the language stops at 0. A difference that changes sign over a region has no single affine
form there. When it is affine in loop indices with integer coefficients, the VM asks the loop that owns an
index to split: with one index exactly where the sign changes, with several by halving the shortest range.
Each region is walked again with every check and placed at its exact offset. Nothing is merged or widened.

## F3. Contract fields are charged or refused

A `qubit_routing_bandwidth` declared in a maintenance contract (`spec maintenance`, `maintenance.<phase>`,
`maintenance@<Code>`, `maintenance@<Code>.<phase>`) is charged per block like the other loads, for the
blocks of the data register and for each live patch. Without the field the contract declares no routing.

A maintenance or factory contract may declare only fields that the VM reads. Any other field is refused with
`SPEC_FIELD`, because an ignored load would admit a listing that exceeds a capacity.

## F4. Sums without a closed form

`Σ v < n . body` normally has a closed form ([declared trip clocks](DECLARED_TRIP_CLOCKS.md)). Where it has
none, and `n` is a number at the point, the VM adds the `n` terms exactly. If `n` varies with a loop index,
that loop is split until `n` is a number. The number of terms in one run is bounded by
`FORMALRV_VM_SUM_TERMS` (400 million by default); past it the run ends as `INCONCLUSIVE` with
`SUM_TERMS_LIMIT`, unless another walk succeeds.

The sum of the steps of a `step` loop is treated in the same way for loops of more than 64 trips and for
regions of a split loop, up to 10⁶ trips. Shorter loops are walked trip by trip.

## F5. Span of a call against its contract

The span of a callee can depend on a loop index through a table. Its interval over the region can exceed the
`runtime` of the contract although no call does. Only in that case the VM takes the largest value of the
span over the points of the region (at most 10⁶ points). This is still an upper bound at every point, so all
later uses of the duration remain correct.

## F6. Ownership refusals of a symbolic region

In a region of several trips a count read from a table is taken at its maximum, and two allocations may then
seem to overlap that never do. When a region of a `step` loop is refused for ownership (`SSA_REALLOCATION`,
`DOUBLE_ALLOCATION`, `USE_AFTER_RELEASE`, `SYMBOLIC_OWNERSHIP`) or for a step that does not fit, the VM
halves the region, down to single trips. Each part is walked again with every check and placed after the
exact sum of the steps before it. A conflict that is real is found again in the walk of its trip.

A gadget walked with parameters that reads a table at a parameter is walked again with that formal at the
caller's value.

The summary caches hold a bounded number of entries in memory and write the others to disk
([VM_NEUTRAL_CACHE.md](VM_NEUTRAL_CACHE.md)).

## F7. Prefix-sum tables

A term that depends on the summation index alone but has no closed form, such as a table read at a table
entry, is summed through a prefix-sum table of at most 10⁶ entries. The table is built once from the exact
terms. See [declared trip clocks](DECLARED_TRIP_CLOCKS.md).

## Gap base

A statement of an `every` loop may start at a time that is affine in the loop index. The trips are then not
copies of each other, and the loop would be split to single trips. The VM avoids this when the statement
ends an idle interval: all work of the frame so far, with its record writes and decodes, has ended by the
least value of the start over the region. The start then becomes the base of the statements that follow,
laid at its upper bound. The fixed part of the trip is exact, and the later part moves as a whole and never
meets the fixed part.

The rule needs trips that do not overlap as laid. If a region walked this way is refused, the loop is walked
again without the rule, and that walk decides.

## Tests

- `ftq_vm/ocaml/test/cases/step_loop_partitions.cases`: steps without a closed form, and regions halved
  after a refusal. `residue_range_splits.cases`: splits inside a residue class. Both hold the figures of the
  statements written out.
- `frame_table.cases` (`a20_gap_base_update`): a frame update behind a gap base.
- `SPEC_FIELD` has cases in `sysprog.cases`, `factory_supply.cases`, `premise.cases` and others.
- `vm_equiv BASE CAND` compares two builds of the VM on the listings of the repository, with contract
  services and with measured services (`FORMALRV_VM_ACTUAL_SERVICES=1`).
- The [differential campaign](VM_DIFFERENTIAL_CAMPAIGN.md) compares loops with their trips written out and
  with an independent sweep of the services.

## Limits

- No theorem in Lean covers these rules.
- No case of the test suite isolates the service staircase.
- The readiness of a record against work that runs in parallel in an outer frame uses laid times, which are
  upper bounds after a moved base.
