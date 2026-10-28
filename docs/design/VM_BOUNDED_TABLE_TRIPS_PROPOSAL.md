# Proposal: upper-bound trip counts over bounded tables in `resource_vm`

Status: approved 2026-10-02 and installed in `ftq_vm/ocaml/resource_vm.ml` on 2026-10-04. The install also carries the changes described in the two addenda below.

The gate for the install (owner decision, 2026-10-04) compared the tree VM with the merged VM:

- GE2021 (16.304 d, md5 c43296e0): identical in default and measured-services modes, and 7–8× faster.
- 591 corpus listings: identical in default mode; in measured-services mode 14 are strictly tighter.
- The `ftq_vm` suite: only the known failures remain, and the borrowed-maintenance tests now pass.

The CainXu kernel listing needs formalrv-8e's VM fork, so it could not be part of the gate.

## Problem

Gidney2025's `.sysprog` at the RSA-2048 point reads two lookup tables in loop trip counts:

- **Where:** 14 loops, all in the lookup gadgets (`gLoop1`, `gLoop3`, `gLoop4`, `gUnloop3`). Each is
  a 0-or-1-trip loop such as `for 0 <= rv_g < Tanf[S + j*2^w1 + tOff]/2^b%2 every 40 ns:`, followed
  by a Pauli-frame update. The same pattern appears in the complementary arm `< 1 - bit`.
- **Table sizes:** `Tanf` has 21640·32768 = 709,099,520 entries; `Tbar` has 4096 times as many
  (2.9·10¹²).
- **What the VM accepts:** explicit tables of at most 10⁶ entries, or `bound[extent, lo, hi]` tables.
  A bounded table is usable only by interval guard analysis.
- **The refusal:** a trip count that reads a bounded table is refused with `NONUNIFORM_LOOP`
  ("universally bounded table Tanf cannot provide an exact execution value").
- **Consequence:** the VM produces no runtime, peak-qubit or service figure for Gidney2025 at paper scale.

## Proposal (general, not Gidney-specific)

In `resource-only-upper-bound` mode only, a loop trip count or step that reads a bounded table is
charged at the upper end of its interval:

- the VM evaluates the trip expression with interval arithmetic over the table's `[lo, hi]` (it
  already has `bounded_table_interval` and `table_affine` for guards) and uses the interval maximum;
- for a bit test `T[i]/2^b%2` the interval is `[0, 1]`, so both arms of an if/else pair are charged.
  This is sound as an upper bound and over-counts by at most one arm per pair. The over-count is
  reported as its own figure: the count of charged arms whose trip came from a bounded table;
- the rule also applies under `--validate-resources` (allocation admission). This is sound because
  the trips that actually run are a prefix of the charged trips, at the same times. A step that reads
  a bounded table is charged at its maximum only after a step-fit check: the step's table-derived
  parts (at most 64 value combinations) are fixed one value at a time. The body is walked under
  each value, and a trip that outlasts its own step refuses with `STEP_FIT`. A table read in an
  `every` period, a timestamp, an address or a loop's lower bound still refuses;
- the JSON gains a field naming every bounded-table read charged this way, so a result never hides
  that it is an envelope. Bounded-table trip counts with interval `[0, 1]` were already charged at
  their maximum before this change, so they are not listed in the field.

## Alternatives

- **Explicit tables:** impossible at paper scale (2.9·10¹² entries).
- **A small instance:** not the paper's scale; AGENTS.md forbids presenting it as the paper result.
- **Compiler side:** emit the bit-conditioned frame updates with a fixed-time slot (`every 40 ns` for
  both arms). This removes the table read from the step expression but not from the trip count, so
  the VM change is still needed.
- **Leave it open:** report Gidney2025's `.sysprog` as compiled and checked (C2/C4/C6) with no VM figure.

## Effect on other audits

None by construction: GE2021 and CainXu do not read bounded tables in trip counts, which is why
their runs pass today. Their figures must be byte-identical after the change, and that is the
regression test.

## Addendum (2026-10-03): stack safety, deferred borrow disjointness, and what "identical" means

The same VM patch carries two further changes, both owner-approved.

- **Constant-stack list functions.** `List.map`, `List.mapi`, `List.concat` and `@` are shadowed at the
  top of `resource_vm.ml` with versions built on `rev_map`/`rev_append`. They build the same lists in
  the same order. This fixes a stack overflow in `rec_pieces` on the Gidney2025 listing at paper
  scale.
- **Deferred borrow disjointness** (approved 2026-10-02).
  - **What changes.** When two borrowed groups of a repeated loop are offset from different free
    parameters, the symbolic walk cannot prove them disjoint. It now records a deferred obligation
    instead of refusing with `LOOP_BORROW_OVERLAP`. Examples are `data[625·(tBase+…)]` against
    `data[625·(cBase+…)]`.
  - **Where it is checked.** The obligation is carried through summaries and checked at every
    concrete instantiation, the same way the record bands are. An overlap that holds for every
    parameter value, or one with no free parameter, still refuses at once.
  - **Why.** Without the deferral, each such loop falls back to an exact walk, trip by trip.
    Gidney2025's `gLoop1` costs 214 exact `powerProduct` walks per prime this way.
- **Regression rule (owner decision 2026-10-03).** GE2021's and CainXu's results must stay identical:
  - every code, line, message and resource figure must match;
  - the one exception is internal loop serial numbers (`loop#N`) inside messages. The deferral lets
    more symbolic walks succeed, so the walk order and the serials change. GE2021's count-only
    refusal keeps its code, line and text apart from `loop#4373 + loop#4374` becoming
    `loop#5327 + loop#5328`;
  - any other difference blocks the install.

## Addendum (2026-10-04): service-busy windows and record readiness in program order

The merged VM patch carries two more changes. The owner approved both on 2026-10-04: the busy windows
after reviewing the before/after figures, and the record-readiness fix as a cleanup of the
VM test failures of 2026-10-04 (all fixed; `ftq_vm/known_failing_tests.txt` is empty).

- **Service-busy windows.**
  - **The problem.** A summarized call or loop used to hold its peak service reservations (gates,
    decoders, classical, routing and ancilla bandwidth) over its whole span. A loop then multiplied them
    by `ceil(width/period)`. So a 100 ns route at the end of a 29 ms trip reserved routing for all
    29 ms, and overlapping trips stacked.
  - **The change.** Every summary now records `busy`, the window in which it holds a nonzero service
    reservation, relative to its start. Absorbing a summary holds its services only over that window.
    An `every` loop multiplies services by `min(count, ceil(busy_len/period))`.
  - **Soundness.** Trips are copies shifted by the period, and outside its window a trip reserves no
    service, so at most `ceil(busy_len/period)` trips reserve one at any instant.
  - **The window's ends.** Event times laid after a variable-length statement are upper bounds. So the
    window's end is an upper bound, and its start is taken no later than the first statement that moved
    the timing base.
  - **Where it is not used.** Contract profiles declare no window, so a substituted profile uses its
    whole declared span. Where no window can be derived, the whole span is used, as before.
  - **Effect.**
    - Gidney2025 `gidneyCompare` routing drops from 1,311,450 to 74,940 qubits/µs (limit 121,680).
    - GE2021 `unaryQROMSegCoh` is unchanged. This is not real demand. formalrv-71 found
      (2026-10-04) that the leaf's member loop is split at trip 1,024 by a quotient in its address.
      Each region then charges its flat peak of 168 × 14,570 over its whole horizon, and the two
      overlap at the seam (4,895,520; the real peak is 168 trips). A staircase charge for split
      `every` regions is being prototyped on this merged source.
    - On 591 small listings: identical in default mode; with `FORMALRV_VM_ACTUAL_SERVICES=1`, 14 are
      strictly tighter and none looser.
  - **Limit.** One window covers all six services, so gates that run through a whole trip stretch the
    routing window too. Per-service windows would be the next tightening; they are not implemented.
- **Record readiness in program order.**
  - **The bug.** `check_records` compared a read with every write of the same cell. That includes a
    rewrite that starts after the read, which is a legal write-after-read on source-register records.
  - **The fix.** Record events now carry their start time. A write or decode that starts after the read
    is ignored, and one that starts at or before it must have completed. The reference Python VM already
    behaved this way. `ftq_vm/test_borrowed_maintenance.py` passes 10/10.
- **Regression rule for this install.** On GE2021 and the CainXu kernel, default-mode results must be
  identical, apart from internal loop serials. With `FORMALRV_VM_ACTUAL_SERVICES=1`, figures may only
  get tighter, and every change is explained.

## Addendum (2026-10-05): GE2021 refinements by formalrv-71

formalrv-71's refinements F1–F6 are installed on top of the merged VM. The rule, the soundness argument and
the skeptic check for each one are in [VM_GE2021_REFINEMENTS.md](VM_GE2021_REFINEMENTS.md). The user's
decision, recorded in the formalrv-71 session on 2026-10-04: every GE2021 result must pass the
independent resource VM, and VM changes are allowed only as general, sound refinements.

- F1: a staircase service charge for the regions of a split `every` loop. It applies to busy-window
  services and removes the double count at the seam in `unaryQROMSegCoh`.
- F2: a two-symbol truncated subtraction in `seval` raises `Split_loop`.
- **F3 (soundness fix):** every maintenance contract form now has its `qubit_routing_bandwidth` read and
  charged: base, `.<phase>`, `@<Code>` and `@<Code>.<phase>`. A contract field the VM does not read is
  refused with `SPEC_FIELD`. Before this, a contract that declared 250× the routing capacity was admitted.
- F4: sums without a closed form are evaluated term by term to an exact numeric bound. There is no sum
  memo under active pins; that is the skeptic's fix.
- F5: a call's span is bounded by its maximum over the region's points.
- F5b/F6: ownership refusals of symbolic step-loop regions are halved down to single trips. Parametric
  walks are retried with table-index formals made concrete. Summary caches are bounded by
  `FORMALRV_VM_CACHE_LIMIT`.

Results with `FORMALRV_VM_ACTUAL_SERVICES=1`:

- **GE2021 (16.304 d, md5 c43296e0): RESOURCE_VALIDATED.** The runtime bound,
  1,408,696,391,683,647 ns, equals the compiler's. Routing peaks at 2,826,580 qubits/µs (99.70% of
  capacity). The run takes about 6,800 s of CPU and 4.4 GB.
- Default mode still refuses earlier, at `relocMajChain`'s contract envelope.

Install gate (formalrv-0e, 2026-10-05):

- The 591 corpus programs are identical to the merged VM in default and measured-services modes.
- The `ftq_vm` suite passes in full: 1,294 tests and 5,018 subtests.

## Addendum (2026-10-05): gap base for a start that varies with the loop index

Owner-approved on 2026-10-05, after the before/after figures.

- **Symptom.** Gidney2025's `gLoop1` starts `powerProduct` at
  `@1395174*w1 + 1395174*(m - (j*w1 + w1)) ns`, which is affine in the trip index `j` with slope
  −8,371,044 ns per trip. A start that varies with the loop index was accepted only after a timing base,
  and the trip has none, so `qvalue_z` raised `Split_loop` and the 214-trip loop was halved down to
  single trips. Each trip then paid the frame's end-of-frame checks: about 150 s per trip, about 9 h
  for the loop.
- **Rule.** Where that statement would raise `Split_loop`, the varying start becomes a timing base,
  laid at its upper bound over the region, with the statement at offset 0. All of these must hold:
  - the start is affine in the index of an `every` loop region being walked symbolically, in the same
    call frame;
  - the frame already has work at exact times;
  - that work, and every record write or decode it completes, ends by the start's minimum over the region;
  - the laid trips do not overlap (width ≤ period).

  If a region walked this way is refused, the frame is restored and the loop is walked again with the
  rule off, so the earlier behaviour decides.
- **Soundness.** This is the existing timing-base rule (`DECLARED_TRIP_CLOCKS`, §2) applied to an idle
  interval of varying length. The fixed part is exact. The shifted part moves together and never meets
  the fixed part, in truth or as laid. With non-overlapping trips, every true trip ends no later than
  laid. One limit is shared with every base: readiness against work that runs in parallel in an outer
  frame uses laid times, which are upper bounds.
- **Effect.** The `gLoop1` cut (W1 = 214) walks in 547 CPU s with one gap base and one truncated-
  subtraction split.
- **Gate.**
  - 591 corpus programs are identical in default and measured-services modes.
  - The `ftq_vm` suite passes: 1,294 tests, 5,018 subtests.
  - 600 synthetic cases against written-out listings give 0 mismatches.
  - GE2021 (16.304 d) is RESOURCE_VALIDATED with every reported field identical to the F1–F6 run.
- **A compiler finding from the same diagnosis.** The varying idle itself was an over-count of the staged
  compiler: a minimum was charged its larger arm, 3.55 s per `gLoop1` trip. The option `min-arms`
  (09a90a88, `QEC_TO_SYS_PASSES.md` F41) fixes it.

## Addendum (2026-10-06): contract-checking stages by formalrv-39 (explicit specs)

Installed from formalrv-39's reviewed patch. The owner's decisions of 2026-10-05:

- every proven spec is explicit, generated by the compiler and tight;
- the machine block is a compiler input in a separate `.machine` file;
- the VM checks a listing against its printed contracts;
- a contract declares its service window.

What the patch adds:

- **V1.** The contract check is also made on summaries reused by translation.
- **V2.** `--require-specs`: every called gadget has a complete constant contract that was checked against a
  body. Measured-services, count-only and bounds-only modes are refused.
- **V3.** `--machine FILE`.
- **V4.** `service_window: lo .. hi ns` in a gadget contract. The measured busy window must lie inside it,
  and default mode charges the caller over the declared window.
- **V5.** Maintenance:
  - a top-level `maintenance background | explicit <round call> | none` line;
  - a `round_body` line, with each load verified against the measured round body;
  - `decoders` recomputed from `decode_batch_rounds` with the VM's decode-duration rule, and refused unless
    the machine declares `decoder_window_rounds`;
  - `spec inputs.<contract>` blocks for fields that cannot be verified.
- **V6.** `--collect-contract-violations`.
- **Also:** `--exact-footprints`, a provenance block with the VM source hash, and the empty-call rule: a call
  of span 0 that holds nothing is charged nothing.

Behaviour without any new option or field: one corpus listing changes. The empty-call listing
`variable_call_decoder.sysprog` goes from `DURATION` to validated.

Install gate (formalrv-33, on the patched source with sha1 30701886…):

- 591 corpus programs: 590 identical in default mode, plus that one listing; 591 identical in
  measured-services mode.
- `ftq_vm` suite: 1,294 passed.
- GE2021 16.304 d: RESOURCE_VALIDATED with every reported field identical.

Known limits, stated by the author: `maintenance explicit <call>` is weak (it does not check that every
block gets a round, or how often); `maintenance none` is only recorded; a logical-ancilla round helper
cannot be a round body.

## Addendum (2026-10-06): two soundness fixes, four walk fixes and the abstract table argument

Installed together after the contract-checking stages. The owner approved each on 2026-10-05/06.

**Two soundness holes.** Both were present in every earlier version, and both are fixed. The finding, the
design and the soundness argument are in
[VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md](VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md).

- **F, non-affine call argument.**
  - A call argument that is not affine in the loop index was abstracted to one interval symbol. The callee
    could use it in an address, and the cross-trip comparison treated it as equal on every trip.
  - Example: `for k < 3: call g(2^k%3, k)` with `ancilla[m + q]` in `g` validated, while the three calls
    written out are refused with `SSA_REALLOCATION`.
  - Fix: if the callee's summary mentions the abstracted symbol, the abstraction declines and the existing
    exact walk decides.
- **G, pairs of allocation sites.**
  - Two private allocation sites of one loop body with different strides were never compared with each other
    across trips.
  - Example: `ancilla[2*k]` and `ancilla[3*k + 1]` both hold `ancilla[4]`.
  - Fix: at every repeated frame, every allocated band must be shown apart on distinct trips from every other
    allocated, borrowed or consumed band. The test is interval separation, exact for equal strides, per-trip
    enumeration up to 65,536 trips, and a gcd test above that. A pair not shown apart splits the loop to
    single trips, where the frame checker decides.
  - Conservative losses, all on clean listings: interleaved nests with different outer strides, and a
    `case i%2` loop from 8 trips up. The second is refused with the message `SSA_REALLOCATION`, which is
    misleading: nothing is reused, the pair was only not proved apart.
- **Independent check by formalrv-39.** 0 of 1,504 conflicting runs admitted, plus 436 new attack listings,
  all refused. The version before these fixes admitted 162.

**Four walk fixes, A–D.** They change no result.

- A: a parameter used as a table index keeps the caller's value. It no longer ranges over the summary
  domain, which had produced the false `ARITHMETIC_OVERFLOW`.
- B: the frame check remembers the box interval per shape pair.
- C: a summary no longer keeps the temporary index of a bounded-step examination.
- D: `symbolic_formals` is cached.

**E, abstract table argument.** Off by default; set `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`. Design:
[VM_ABSTRACT_TABLE_ARGUMENT.md](VM_ABSTRACT_TABLE_ARGUMENT.md).

- A call argument that reads a table at a caller-loop index is bound to an interval symbol and the callee is
  walked once.
- The walk is kept only if the table value reaches nothing but 0/1 guards and the callee's summary does not
  mention the symbol. Any other use declines.
- The JSON lists the abstracted arguments and the declined calls.
- A figure obtained with it is an envelope over the supplied table and is reported as such.

**Gate**, on the source with sha1 0c7b5817…, which the gated binary embeds:

- 591 corpus programs identical in both modes.
- `ftq_vm` suite: 1,294 passed.
- The four reproductions are refused.
- GE2021 16.304 d: RESOURCE_VALIDATED with every reported field identical. Its status did not rest on
  either hole.
