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

## 7. The clean listings that are refused in loop form (reported, not fixed)

| Probe | Code | Cause | Kind |
|---|---|---|---|
| `c1`, `c2`, `c3`, and `d3` from N = 37 (`case` arms at different addresses) | `LOOP_PRIVATE_ALIAS` | The arms' sites share one stride and form one group; REPO 1875 compares the group's hull with the stride (`10 < 2010`) instead of the sites with each other. | Conservative by design, but needlessly: the exact equal-stride test fix G uses for different groups would admit it. |
| `b2x` (`10*i + 1000*(12 - i)`) | `DOUBLE_ALLOCATION` | After the split at 13 the two regions are compared in the parent frame by their hulls; the descending region's hull covers the other's addresses. | Conservative by design (hulls of regions). |
| `a4` (`i%3`, `i/3`) from N = 16 | `NONUNIFORM_LOOP` "loop partition could not be localized (loop#1%3=0 at 3)" | From 16 trips the remainder takes the residue-class path (REPO 526: more than 4 blocks). Inside a class the quotient then asks for a split on the class symbol, which no loop owns; the request reaches the top level unhandled. N = 15 takes the block path and is admitted. | **Looks like a bug**: a missing fallback from the class walk to blocks, not a decision. |
| `r6` (retained address with the presence form) | `NONCONTIGUOUS_RETURN` | In the two-trip region between the cuts the address is `i + 1000*(i - 11)`: stride 1,001 for 1-qubit sites. REPO 2044 requires returned storage of a region to be one contiguous interval, because a hull would invent qubits. | Conservative by design; a single-trip fallback for that region would admit it. |

## 8. Open questions for the owner

1. Install H as it is (peak only), or first add the retained-volume correction of 6.2?
2. Classical memory is left flat (section 4a). Should it get its own staircase, in a separate step
   with its own gate?
3. Is the `a4` refusal to be fixed now (it is independent of H)?
