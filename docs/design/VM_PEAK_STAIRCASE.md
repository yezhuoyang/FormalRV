# Design H: a memory staircase for the regions of an `every` loop

Status: design and scratch prototype, for the owner's decision. Nothing is installed. It changes a
reported figure (`peak_qubits_upper_bound`, and what is derived from it), downwards only.
Labels: **REPO** = the tree file `ftq_vm/ocaml/resource_vm.ml` (sha1 0c7b5817…, line numbers of that
file). **PROPOSAL** = this design. **MEASURED** = run in this folder on 2026-10-06; the numbers are in
section 5.

## 1. Recommendation

Adopt H. One region of an `every` loop is charged as a staircase of its trips instead of one box:

- each trip adds its retained storage once, when it starts;
- the first `o` trips add the rest of a trip's peak when they start, and the last `o` trips take it
  away when they end (`o` = trips in flight, the bound the VM already uses);
- nothing else changes: not the trip's peak, not `o`, not times, ports, services or records.

Split loops need no special case. Each region lays its own staircase, and across a seam the trips
still running from one region plus those already started in the next are at most `o` in total.

MEASURED: all 35 probes that the VM admits are now equal to the written-out form at six pitches
and every trip count; the GE2021 phase-up call goes from 3,245,757 to 2,393,067 qubits (printed
contract 2,570,463); the corpus and the test suite do not change. The build to gate is `vm_H3.exe`.

## 2. Mechanism of the over-count (REPO)

1. A region of `count` trips is summarized with one number (4132):
   `peak = (count-1)*max(0, retained) + overlap*child.peak`,
   with `overlap = min(count, ceil(width/period))` (4114).
2. `absorb` lays that number as one box in the frame that holds the loop: `+peak` at the region's
   start (3450) and `retained - peak` at its end (3471).
3. A split loop is walked as `region first pivot; region pivot last` (4180). Each region is a box.
   Region r starts when its first trip starts and ends when its last trip ends, so two neighbours
   overlap in time for `width - period`. The frame's sweep (2528) adds whatever is live: both
   boxes, each already at `overlap` trips. That is the seam: up to `2*overlap` trips charged where
   at most `overlap` run.
4. Retained storage without a split: `child.peak` already contains the trip's own retained
   qubits, and `(count-1)*retained` adds one share for every other trip. The `overlap` trips in
   flight are among those others, so `overlap - 1` shares are counted twice.
5. Services had the same seam. F1 (`staircase`, 2590; `docs/design/VM_GE2021_REFINEMENTS.md`, F1)
   replaced the service box by `o` up-steps and `o` down-steps. It left memory alone: its text says
   "only service events change". Its construction is exactly what memory needs, plus one term for
   retained storage.

## 3. The rule (PROPOSAL; prototype `tools/patch_h.py`, patch `patches/H.patch`)

For one region: `n` trips, period `p >= 0`, body span `width`, region length `duration`, body peak
`unit`, `kept = max(0, body retained)`, `o` as above. Times relative to the region's start.

| Step | Amount | When | How many |
|---|---|---|---|
| a trip has started | `+kept` | `j*p` | j = 0 .. n-1 |
| a trip is in flight | `+(unit - kept)` | `j*p` | j = 0 .. o-1 |
| one of the last trips has ended | `-(unit - kept)` | `min(duration, width + (n-o+k)*p)` | k = 0 .. o-1 |
| the region ends (as today) | `retained_total - n*kept` | `duration` | 1 |

- Above 4,096 steps of a kind, consecutive steps are grouped at the group's earliest up and latest
  down (the F1 cap, `staircase_groups`, 2587).
- The flat box stands, unchanged, when any of these fails: `p >= 0`; `1 <= o <= n`;
  `unit >= kept`; the region's peak is exactly `(n-1)*kept + o*unit`; every up-step is before its
  down-step; the trips were not laid from a gap base (their starts are then upper bounds).
- `step` loops are not touched: their trips run one after another and the existing figure
  `(count-1)*kept + child.peak` is already exact.

## 4. Soundness

Claim: at every instant, for every valuation, the staircase is at least the qubits the region holds.

- **What is exact, what is a bound.** A trip's start `j*p` is exact for an `every` loop, or a lower
  bound when the body has a moved base (REPO 2553–2559, `lower`). A trip's end `width + j*p` is an
  upper bound. `unit` is an upper bound of what a running trip holds. After its end a trip holds
  exactly its retained storage. `o` is the REPO bound on trips running at once.
- **The bound.** At time t let S trips have started, I of them running. The region holds at most
  `I*unit + (S - I)*kept = S*kept + I*(unit - kept)`. A(t) = the "+kept" steps fired is at least S
  (starts are not later than charged). I is at most `min(A, o) - D`, D = down-steps fired: F1's
  lemma (REPO 2575–2581), which uses only that at most `o` run at once and that down-step k fires
  no earlier than trip `n-o+k` ends. So the curve `A*kept + (min(A, o) - D)*(unit - kept)` bounds
  the region.
- **Negative retained storage** (a trip that releases the caller's qubits): `kept = 0`, the ended
  trips are counted as holding nothing, and the whole release is taken at the region's end. This
  is the existing convention (REPO 4128–4130).
- **Never above today's figure.** The curve is at most `n*kept + o*(unit - kept)`, which is at most
  `(n-1)*kept + o*unit`. So no check that passes today can fail.
- **Seams.** Nothing is assumed about neighbours. Two regions' curves are added by the sweep, and
  each bounds its own trips; the sum bounds the loop.
- **Same instant.** The sweep orders events at one time by line, then by amount, negative first
  (REPO 2529–2530). A down-step and an up-step of one loop at the same instant are netted in that
  order: this is the half-open trip window that `overlap = ceil(width/period)` already assumes.
- **Classical memory.** Not staircased; see section 4a.

## 4a. Classical memory is deliberately left flat

- **What is kept.** For a region laid as a staircase the classical-memory events are the two the flat
  charge lays, with the same amounts and the same sort keys: the region's classical peak (its
  Pauli-frame part `2*peak` included) from start to end. Every classical-memory figure of every
  frame is then what the tree VM gives. MEASURED: section 5, the four-configuration corpus.
- **Why.** The classical figures are built from more than the qubit curve: record and syndrome
  liveness, decoder buffers, and a tail profile. A staircase for them needs its own argument and its
  own gate. H is about qubits.
- **One number does follow the qubit peak**: the program-level `classical_memory_breakdown.pauli_frame`,
  defined as 2 x `peak_qubits_upper_bound`. It gets smaller with the peak, never larger.
- **A defect of the first prototype (vm_H2), found by the outside review and fixed in vm_H3.** REPO
  `classical_sweep` (2200) orders the events of one instant by line and then by the qubit amount
  recorded in the event (`cmem`), so that a region's end (negative amount) is taken before the next
  region's start (positive). vm_H2 recorded 0 for both, the order became start-then-end, and two
  regions' classical peaks were added at a seam: 11 corpus listings reported more classical memory
  and one limit listing was refused. vm_H3 writes the classical events with the flat amounts
  (`cevent`), separately from the qubit steps (`qevent`).

## 4b. `FORMALRV_VM_STAIRCASE_GROUPS`

- REPO 2587: an environment variable of F1, default 4096. It is the largest number of steps of one
  kind that one region may lay. Above it consecutive steps share one up-step at the group's earliest
  time and one down-step at its latest.
- H uses the same cap for its three kinds of steps. A smaller value gives a coarser curve that is
  still a bound and still at or below the flat box (ups move earlier, downs later). With 1 the
  in-flight part is one box and only the retained part is corrected.
- It is a cost cap, not a tuning knob for results: at the default no GE2021 region is grouped
  (129 and 168 steps). PROPOSAL: keep it, documented here and in F1's section; do not expose it as a
  command-line option. MEASURED with 1, 2 and 3 on the probe set: no under-count; 8, 8 and 9 of the 35
  admitted probes stay exact, the others are above the written-out form (coarser, as designed).

## 5. Evidence (MEASURED)

See `out/RESULTS_H.txt`; the block headed "Final build vm_H3.exe" is the one that counts.

- Probes at six pitches: exit 0; 35 exact, 0 over-count, 6 refused in loop form (not peak findings, section 7).
- GE2021 phase-up: 3,245,757 -> 2,393,067 (printed contract 2,570,463).
- Corpus, 591 programs, four configurations (default and measured-services, each with and without
  `--classical-memory`, all with `--report-contracts`): identical to the tree VM in every field.
- `ftq_vm` suite: 1,294 passed. Random differential test: 600 listings x 2 modes, 0 violations.

## 6. What stays over-counted (all sound)

Items 1 to 4 are the outside review's list (`peak_probes/README_H.md`, with its figures); 5 and 6 are mine.

1. **The shape of one trip.** A trip is a box at its own peak for its whole span: a second band
   requested late, a band released early, a band present only on some trips (the guard is charged
   on every trip), a retained qubit requested late (charged from the trip's start). Exact would
   need the body's own curve repeated, not its maximum. (PROPOSAL, not prototyped.)
2. **A call is a box at the gadget's peak.** A gadget that holds a loop is charged its (now exact)
   peak for its whole span by its caller; calls overlapping in time add their peaks.
   Review: `gadget_reuse` 161 against 115 (tree 203).
3. **A pipelined loop inside the trip of another pipelined loop.** The outer trip is a box.
   Review: `after_variable_statement_pipelined` 148 against 83 (tree 172).
4. **Retained storage released by another loop.** The release is taken at that region's end.
   Review: `release_loop_after` 98 against 87 (tree 105).
5. **Qubit-time volumes of retained storage** (`location.qubit_ns_all`, `qubit_ns_block_allocations`).
   REPO 4141 charges `count*kept*horizon`: every trip's retained qubits for the whole loop. Exact is
   `kept*period*count*(count-1)/2` plus the body's own volume. MEASURED on `r0_plain`: 495,400 against
   386,200 written out. H does not change it. Splits do not affect volumes.
6. **Trips laid from a gap base**: flat box, as today.

## 7. The clean listings that are refused in loop form (reported; `a4` fixed on 2026-10-12)

| Probe | Code | Cause | Kind |
|---|---|---|---|
| `c1`, `c2`, `c3`, and `d3` from N = 37 (`case` arms at different addresses) | `LOOP_PRIVATE_ALIAS` | The arms' sites share one stride and form one group; REPO 1875 compares the group's hull with the stride (`10 < 2010`) instead of the sites with each other. | Conservative by design, but needlessly: the exact equal-stride test fix G uses for different groups would admit it. |
| `b2x` (`10*i + 1000*(12 - i)`) | `DOUBLE_ALLOCATION` | After the split at 13 the two regions are compared in the parent frame by their hulls; the descending region's hull covers the other's addresses. | Conservative by design (hulls of regions). |
| `a4` (`i%3`, `i/3`) from N = 16 | `NONUNIFORM_LOOP` "loop partition could not be localized (loop#1%3=0 at 3)" | From 16 trips the remainder takes the residue-class path (REPO 526: more than 4 blocks). Inside a class the quotient then asks for a split on the class symbol, which no loop owns; the request reaches the top level unhandled. N = 15 takes the block path and is admitted. | A bug, fixed on 2026-10-12 for `every` loops (it stopped the Cain–Xu listing at its multiplication loop): the loop takes the class's request, cuts its region at the pivot and walks each part again. Cases: `ftq_vm/ocaml/test/cases/residue_range_splits.cases`. |
| `r6` (retained address with the presence form) | `NONCONTIGUOUS_RETURN` | In the two-trip region between the cuts the address is `i + 1000*(i - 11)`: stride 1,001 for 1-qubit sites. REPO 2044 requires returned storage of a region to be one contiguous interval, because a hull would invent qubits. | Conservative by design; a single-trip fallback for that region would admit it. |

## 8. Open questions for the owner

1. Install H as it is (peak only), or first add the retained-volume correction of 6.2?
2. Classical memory is left flat (section 4a). Should it get its own staircase, in a separate step
   with its own gate?
3. The `a4` refusal is fixed (section 7); it was independent of H.

## 9. Design T: the tail of a trip (PROPOSAL, 2026-10-12, formalrv-47 for formalrv-3d; prototyped on branch `vm-tail`, 9.9)

This is item 1 of section 6, "the shape of one trip", in the one form that needs no curve to be
repeated: a trip in flight is charged what it can still hold at its age, not its peak.

### 9.1 Why (MEASURED on Gidney2025, compiler only)

The adder's carry cell (`gidneyInterior`) spans 489,619 ns. For its first 150,250 ns it holds one
`|AutoCCZ>` request, 29,961 qubits (5,625 for the nine blocks, 24,336 of factory workspace, released
when the state arrives); after that it holds a few thousand. The machine of the current point
(1,048,000 qubits) has about 41,000 qubits beyond the data and its maintenance. Two cells overlap
only by the next cell's request beside the current cell's surgery, about 35,000 qubits at any
instant, but H charges `o * unit` = 2 x 31,000, so the scheduler (which mirrors the VM:
`Sysc_schedule.pipeline`, `most = budget / live_peak`) keeps the cells apart. With 40,000 more
qubits the same program and compiler overlap them: the loop's period goes from 489,619 to 339,369
ns, an addition from 35.9 to 31.5 ms, a prime from 58,470,463,800 to 56,433,936,510 ns (-3.5%).
The rule below gives that at 1,048,000 qubits, and applies to every pipelined loop whose trip
releases most of its qubits before it ends.

### 9.2 What a summary carries

One more field, `tail : (Z.t * int) list option`. `Some [(t_1, u_1); ...; (t_k, u_k)]`, times
increasing from `t_1 = 0`, levels strictly decreasing, `k <= 8`:

    for every valuation and every instant at local time s >= t_i, the frame holds at most u_i qubits.

So `u_1` is the peak and the function `tail(t) = u_i` on `[t_i, t_{i+1})` never increases. `None`
means "no information": every use below then takes the peak, which is today's charge.

- **The origin of its times** is the frame's clock 0, the time a call of the frame is laid at, not
  the summary's `start` (its earliest event): `u_1` holds from 0 to the first drop, whenever the
  frame's first event is. `absorb` at a call then needs no shift. Where a summary is handed on with
  its port times moved (`rel` in the per-trip absorbs of a `step` loop, in the `when` body and in
  the `case` join, which subtract a start), the field goes through the same `rel`; a time that
  becomes negative is 0.

- **Where it comes from.** `sweep` already walks the frame's memory events in time order and keeps
  the running level; `tail` is the suffix maximum of that level (one backward pass over the same
  sorted list), never below `max(0, retained)`. It is cut to 8 steps by raising levels (a step is
  merged into the step before it, which is higher): an upper bound stays an upper bound.
- **When it is `None`.** When an event time of the frame is not exact as an offset from the
  frame's start: a statement has moved the frame's base (`sweep`'s `lower` is given, or the frame is
  `inexact`), or the frame was laid from a gap base. Laid times are then upper bounds of the true
  ones, and a level read at "age t" could be read too late. A summary served from the arm memo or
  the case memo carries whatever the walk that made it computed: `None` or not is a property of
  the kept value and is not evaluated again at reuse (a kept arm has no inherited base and no
  pins, by the memo's own conditions).
- **A span that varies.** A frame whose end varies with a loop symbol (`exact <> None`) but whose
  base has not moved keeps its tail: its events are at exact offsets from its start, and after an
  early end it holds its retained storage, which no level is below.
- **Size.** At most 8 pairs per summary; a kept summary (call cache, arm memo, case memo) grows by
  that. No site, no symbol.
- **Every place that builds a summary from others**, so that none keeps a field it should not:

  | Place | The field |
  |---|---|
  | `sweep` (a walked frame) | computed, or `None` (above) |
  | the region of an `every` loop, of a `step` loop | `None`: the region lays its own steps in the frame that holds it |
  | `joined` in the `case` handler, `merge_exclusive` (residue classes) | pointwise maximum (9.5); one `None` gives `None`. The kept join of a `case` holds the field as part of its value, and `memo_same` compares it; the key does not change |
  | the one-arm and skip-arm branches of `case` | nothing: the arm is walked in place |
  | `apply_contract`, with and without `~reuse` | the levels capped by the charged peak, `u_1` the charged peak (9.5). The call cache keeps the charged summary with that field; a template keeps the measurement with the measured field, and a translated template gets the cap when its contract is applied again |
  | `instantiate`, `translate_template`, `rename_summary` | copied |
  | the call handler's clip to the declared span | a step at or after the span is dropped: from there on the caller charges the retained storage only |

### 9.3 The rule for one region of an `every` loop

With section 3's names, `tail` the body's field, and `T(t) = max(kept, tail(t))` for `t < width`
(`kept` from `width` on), the region is charged

| Step | Amount | When | How many |
|---|---|---|---|
| a trip has started | `+kept` | `j*p` | j = 0 .. n-1 |
| a trip is in flight | `+(T(j*p) - kept)` | `j*p` | j = 0 .. o-1 |
| one of the last trips has ended | `-(T((o-1-k)*p) - kept)` | `min(duration, width + (n-o+k)*p)` | k = 0 .. o-1 |
| the region ends (as today) | `retained_total - n*kept` | `duration` | 1 |

and its peak is `(n - o)*kept + sum over j < o of T(j*p)`: `unit` for the youngest trip, the tail
at one period for the one before it, and so on. H is the case `T = unit` on `[0, width)`.

T applies where H applies (section 3's list) and, in addition, the trips' starts are exact: the
body has no moved base. Otherwise H stands.

### 9.4 Soundness

Claim: at every instant, for every valuation, the curve of 9.3 is at least the qubits the region holds.

1. *Ages.* An `every` loop starts trip j exactly `j*p` after the region's start (no moved base, no
   gap base). At time t let J be the last trip started and x = t - J*p >= 0. Of the trips still
   running, the i-th youngest (i = 0 for the youngest) has index at most J - i, so its age is at
   least x + i*p >= i*p. This holds whichever younger trips have already ended.
2. *One trip.* A running trip of age a holds at most `tail(a)` (9.2), and `tail` never increases, so
   the i-th youngest running trip holds at most `tail(i*p) <= T(i*p)`. An ended trip holds its
   retained storage, at most `kept`.
3. *The sum.* With S trips started and R of them running, the region holds at most
   `(S - R)*kept + sum over i < R of T(i*p) = S*kept + sum over i < R of (T(i*p) - kept)`. Every
   term of the last sum is nonnegative, so the bound grows with R.
4. *Counting.* S is at most the `+kept` steps fired (starts are exact). R is at most
   `min(S, o) - D`, D the down-steps fired: F1's lemma, as in section 4 (at most `o` run at once;
   down-step k fires no earlier than trip `n-o+k` ends). The curve after D down-steps is
   `A*kept + sum over i < min(A, o) - D of (T(i*p) - kept)`: the down-steps remove the terms of the
   highest ranks first, which is what the end of the oldest running trip does to the ranks.
5. *Never above H.* `T <= unit`, term by term. So no check that passes with H can fail.
6. *Seams, same instant, classical memory:* as in section 4, unchanged.

The argument uses nothing about the body but the sentence of 9.2. That sentence is the soundness of
the frame's own peak, read at each instant instead of at the maximum: the level `sweep` keeps bounds
the frame's qubits at every exact time, a child being a box (or, below, a decreasing curve) that
bounds it.

### 9.5 How `tail` composes

The three places where the flat charge is taken today:

- **A call.** Today the caller lays a box at the callee's charged peak over the call's span. With a
  callee `tail`, it lays the decreasing curve: `+u_1` at the call's start, `-(u_i - u_{i+1})` at
  start + `t_{i+1}`, and the step down to the retained storage at the end, as now. A call is laid
  at an exact time or from a moved base; in the second case the box stands (the callee's age is not
  known), which is `tail = None` for this use. Where a declared contract replaces the measured
  peak, `u_1` is the contract's figure and the later levels are the measured ones, each capped by
  it. Without this step the rule does nothing for Gidney2025: the loop's trip is one call, and a
  box at the cell's peak has a flat tail.
- **The join of a `case`'s arms** (and of residue classes): the pointwise maximum of the arms'
  tails, each shifted to the join's start (an arm that starts later keeps its first level before
  its start). A maximum of non-increasing functions never increases. One arm with `None` gives
  `None`.
- **A nested `every` region.** Nothing to compose: the region lays its steps (H's or T's) as events
  of the frame that holds it, and that frame's `tail` is the suffix maximum of all its events. The
  region's own summary carries `None`.

A `step` loop's trips run one after another, and its charge `(count-1)*kept + peak` is unchanged;
its body's `tail` is not used.

### 9.6 What the compiler has to mirror

`Sysc_schedule.pipeline` bounds the trips in flight by `most = budget / live_peak` and raises the
unit's live peak by `overlap * live_peak`; both become the sum of 9.3 over the placed segment's own
live profile (the scheduler already superposes the copies exactly for C6, `superposed`). A packed
call is "its private ancillas live over its window" (`place_call`); it needs the callee's tail as
the VM lays it. The compiler may be less precise than the VM, never more: a listing whose trips
overlap more than the VM's rule admits is refused by the VM.

### 9.7 Tests (to write with the code)

1. *Against written-out loops.* For generated bodies (requests and releases at random offsets,
   calls of small gadgets, a nested loop, a `case`), periods and trip counts, compare the loop form
   with the same trips written out statement by statement, which the frame checker charges event by
   event: the loop's `peak_qubits_upper_bound` is never below the written-out one (soundness), and
   never above H's (9.4, item 5). The 35 probes of section 5 run again with both properties.
2. *Exactness where expected.* A body whose level never rises after its maximum (a request, then
   releases) gives the written-out figure at every pitch.
3. *Fallbacks.* A body with a moved base, a trip laid from a gap base, and a call laid from a moved
   base each keep H's figure exactly.
4. *Kept summaries.* The call cache, the arm memo and the case memo hold the field: memo on, off
   and check mode agree.
5. *The papers.* GE2021 and Gidney2025 listings: figures move downwards only, verdicts do not change.

Test 1 is the gate and is a dune test of `ftq_vm/ocaml/test` with its generator in OCaml: the
written-out loop is the oracle for soundness.

### 9.8 What moves outside the VM, and the order of work

- **Figures of record.** `peak_qubits_upper_bound` goes down wherever a pipelined loop, or a call
  under one, has a trip that releases before it ends: the papers' recorded verdicts, rows of
  `ftq_vm/ocaml/test/expected.tsv` and the cases that state a peak. Moving figures of record is an
  owner decision by itself. The suite's expectations are regenerated under one check: none moves
  up, and each one that moves is equal to the written-out loop's figure or lies between it and H's.
- **The compiler's mirror (9.6) is designed together with the field**, not after: it decides
  whether a listing gains anything, since a loop the scheduler keeps apart is not charged less.
- **Not before the Cain-Xu verdict** (formalrv-3d, 2026-10-12, who reviewed this section and asked
  for 9.2's origin and table, the clip and 9.8).

### 9.9 The prototype (2026-10-12, branch `vm-tail`) and where it differs from 9.2 to 9.8

Written by formalrv-47 for formalrv-3d's review, gates and landing. Nothing of it is on the shared
branch.

- **A mode, not the default: `--memory-tails`** (or `FORMALRV_VM_MEMORY_TAILS=1`). A verdict taken
  with it has `memory_tails: true`; `--require-specs` refuses it, as it refuses measured services.
  - Why. With the rule always on, 18 cases of the suite moved, five of them from a refusal to a
    validation: `call_memory`'s `test_boundary_uses_return_not_internal_release`,
    `test_machine_counts_full_call_memory`, `test_program_counts_full_call_memory`,
    `test_parent_counts_child_reservations` and `test_hand_calculations.4`. Those names state the
    default rule: a call's memory is counted in full until the call returns. Replacing it for every
    verdict is more than "figures move downwards" (9.8) and was not what the owner was asked.
  - What it means for 9.8. No figure of record and no expectation moves: without the option no
    frame computes a tail. An audit that wants the figure opts in and says so with its verdict.
    Whether the default should change is a separate question for the owner.
  - What the mode's peak is: that of the storage the bodies hold at each instant, as a program with
    every call and trip written out is charged. Where a case notes the Python VM's figure
    (`call_memory` 3, 2, 2, 4, 2, 2; `call_return` 3, 3; `automatic_composition` 2) the mode
    gives that figure; the default gives 4, 4, refused, 6, 4, 4; 4, 4; 4.
- **Classical memory in the mode** (found by formalrv-8c's gates: a reported figure the mode moves).
  - The classical-memory curve is not touched: its events carry the amounts of the default rule, as
    for a staircase (section 4a). No tail is threaded through it.
  - `classical_memory_breakdown.pauli_frame` is 2 x `peak_qubits_upper_bound` (section 4a), so it
    follows the mode's peak: two bits less for each qubit the peak falls.
  - `classical_memory_peak_bits` is the smaller of the curve's total and the sum of the breakdown's
    parts at their own bounds (the Pauli frame, the decoder buffers, the stored tables, the two
    registers' widths). Where the curve's total is the smaller the figure does not move
    (Gidney2025's Z readout: 7,402,942 with the mode and without it, the Pauli frame 2,039,336 ->
    2,031,818). Where the sum is the smaller it falls with the Pauli frame (case
    `the_pauli_frame_follows_the_qubit_peak`: 660 -> 260 bits for a peak of 330 -> 130). It never
    rises.
  - Sound for the reason the peak is: the frame holds two bits for each qubit held at one time, and
    the mode's peak bounds the qubits held at one time.
- **What a step at an instant bounds** (this replaces the one sentence of 9.2). Times are whole
  nanoseconds, and the events of one instant are taken one by one, in text order.
  - If none of the values passed while an instant's events are taken is above the level before the
    instant (the instant only releases), the tail drops to the new level at that instant.
  - Otherwise the tail holds the largest value passed at the instant, and the new level from the
    next nanosecond on.
  - So `tail(t)` bounds: the level after the events of instant t, every later level, and every value
    passed at t that is above the level before t. A value passed at t that is not above the level
    before it is bounded by that earlier level, which `tail(t - 1)` bounds.
  - Why not simply "the largest value passed at the instant": an instant with two releases would
    then hold the level after the first release until the next step. Found by the generator test
    (a loop charged 254 where its trips written out hold 236).
- **The region rule at an instant where a trip starts** (this completes 9.4, items 1 to 3). Call
  `C_i = T(i*p)` the charge of the trip that is i periods old, `C_0 = unit`.
  - Between two starts the trip charged `C_i` has an age above `i*p` and below `(i+1)*p`, where it
    holds at most `tail(i*p)`.
  - At an instant where a trip starts, the written-out trips stand in trip order, so the older
    trips' statements of that instant are taken before the new trip's. While they are taken, the
    trip charged `C_i` passes through its level before the instant, through values not above it,
    and through values that `tail((i+1)*p)` bounds: all at most `C_i`, and the new trip holds
    nothing yet. The region is within the charge of the period before.
  - When the new trip's statements are taken, each older trip is at its level after the instant, at
    most `tail((i+1)*p) = C_(i+1)`, its new charge, and the new trip holds at most `unit`.
  - Two conditions beside H's: all `o` up-steps are before the first down-step (a clipped region may
    break this; H's steps then), and at most `FORMALRV_VM_STAIRCASE_GROUPS` trips in flight (the
    aged steps are not grouped).
- **A base that moves after a child's curve was laid** (formalrv-3d's question). The curve's steps
  stay at their exact times. `advance` makes a varying statement's end the base only when that end
  is, at every point, at or after the latest laid end of every earlier statement, and `absorb` puts
  a child's whole span into that latest end; so no statement laid from the new base, at an
  upper-bound time, can fall inside the child's span, where the curve (unlike the box) is not
  constant. A child absorbed after a base has moved is a box (`has_base ()`).
- **The clock of a tail** is that of `busy`: the frame's own clock for a walked frame (for an arm or
  a loop body, the clock of the frame that holds it), relative to the absorb start for a summary
  handed to `absorb`. The join of a `case` reads each arm's tail from the join's `start`; residue
  classes are joined on the body's clock without a shift.
- **`apply_contract` is not touched.** 9.5 assumed a declared contract replaces the measured peak.
  It does not: the contract's `qubits` is checked against the footprint, and only services and the
  busy window change. The tail is the measured one.
- **A step loop's trips walked one by one** carry their tail through the same shift as a `when`
  body (9.2's table said so); the region of a step loop and of an `every` loop carries none.
- **Tests that exist** (9.7).
  - `ftq_vm/ocaml/test/tail_loops.ml`, in the suite with a fixed seed: 9.7's test 1, with the
    oracle "every statement of every trip written out" and four forms of each body (loop of calls,
    loop of statements, calls written out, statements written out). It checks 9.7's items 1 and 2
    and 9.4's item 5. Five seeds of 400 bodies by hand: 5,200 forms, none below the oracle, none
    above its own figure without the mode.
  - `ftq_vm/ocaml/test/cases/tail_of_a_trip.cases`: ten cases with their figures.
  - By hand: `FormalRV/Examples`, 560 listings in two configurations, the mode against the
    default: 16 pairs differ, all in `peak_qubits_upper_bound`, all downwards.
  - Not written: 9.7's item 3 (a body with a moved base, a trip laid from a gap base, a call laid
    from a moved base: the box stands there by `has_base ()` and `gap_taken ()`, read, not
    tested), and item 5, the paper listings.
- **Gidney2025's cell loop** (`for ... < nSeg - 1 every ...: call gidneyInterior(...)`): formalrv-3d's
  diagnostics of 2026-10-12 show the memory staircase on each of its 19 walks, no cut by a sign or
  an operand, and no moved or inexact base in `gidneyForwardProp`. So the mode reaches it. Compile
  only, the cells overlap on a machine with 40,000 more qubits under the default charge: a period
  of 288,510 ns instead of 438,760 ns, a prime of 29.06 s instead of 31.19 s (6.8% less). Whether
  that schedule fits 1,048,000 qubits under the mode is the VM run that has not been made.
- **Gates before the landing** (formalrv-8c, 2026-10-12; the VM built from this branch against the VM
  of the commit before it, by pieces: a piece is the listing with the program's body reduced to one
  top-level statement, `--statement K`).
  - Mode off, nothing moves: the corpus (`vm_equiv` on `FormalRV/Examples`, 2,800 pairs: no verdict
    difference, no work-counter change), the randomized check (5,436), 100 generated listings eleven
    ways; the 6 pieces of Gidney 2025's current point and the 8 of GE2021 (its inverse QFT at 64
    exponent qubits): equal in every verdict field, work counter and diagnostics line.
  - Mode on, the same 14 pieces: every one validates, with the runtime it has without the mode and a
    peak that is equal or lower (Gidney: mzDescending 1,019,668 -> 1,015,909, gGradientPrep
    1,040,563 -> 1,030,947, the others unchanged; GE2021: the exponentiation 16,096,437 ->
    16,079,405, the measurement and readout 13,983,203 -> 13,923,507). The fields that move are
    `memory_tails`, `peak_qubits_upper_bound` and, with the peak, `classical_memory_breakdown.pauli_frame`
    (see "Classical memory in the mode").
  - The generator on four more seeds of 400 bodies (7, 1001, 31337, 424242): 4,160 forms, none below
    the trips written out, none above its own figure without the mode.
  - Two readings of the handler. With the block join of a `case` (not landed) the mode must not be
    combined as it stands: `tail_join` cuts its steps to eight, so a join taken in groups need not
    give the list the join of all arms gives.
