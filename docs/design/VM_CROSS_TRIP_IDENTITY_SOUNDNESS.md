# Finding: the non-affine-argument abstraction admits listings it should refuse

Tree VM: `ftq_vm/ocaml/resource_vm.ml` at 44bedf9f, no flags. Line numbers are of that file.
Everything here was run on 2026-10-06 with `vm_tree.exe` (a build of that file).

## Verdict

**The existing path is unsound.** A call inside a loop, with an argument that is not affine in the
loop index, is admitted when the callee uses that argument in an address and two trips really use
the same qubit. The same calls written out trip by trip are refused.

## Minimal examples (in this folder)

| Looped form | Tree VM | Written-out form | Tree VM |
|---|---|---|---|
| `ssa_loop.sysprog` | RESOURCE_VALIDATED | `ssa_flat.sysprog` | ERROR SSA_REALLOCATION "retired allocation identity reused" |
| `busy_loop.sysprog` | RESOURCE_VALIDATED | `busy_flat.sysprog` | ERROR QUBIT_BUSY "operand is reserved until 150 ns" |

`ssa_loop`: `for 0 <= k < 3 every 1200 ns: call g(2^k%3, k)`, and `g(m, q)` requests, uses and
releases `ancilla[m + q]`. The trips use `ancilla[1]`, `ancilla[3]`, `ancilla[3]`: trips 1 and 2
allocate the same identity.

`busy_loop`: the same call every 50 ns, and `g` applies a 100 ns `H` to `data[m + q]`. Trips 1 and 2
both act on `data[3]`, 50 ns apart.

## Mechanism

1. 3697–3707: `2^k%3` fails as "nonaffine loop-dependent operand", and the argument is bound to a
   symbol with interval [0, 2] (`range_eval_z`, 915).
2. The callee is walked once. An operand's address may contain the symbol: 1228–1252 only require
   the interval's lower end to be non-negative. The comment at 276–281 says "any exact use refuses";
   for an address it does not.
3. The callee's summary keeps the sites `ancilla[symbol + loop#k]` / `data[symbol + loop#k]`.
4. The loop repeats the summary (`repeat_ports`, 1711). Its cross-trip checks strip only the loop
   symbol and compare what is left as if it were the same on every trip:
   - private identities, 1735–1742: groups keyed by `List.remove_assoc symbol s.base.terms` and the
     loop coefficient; a coefficient of 1 on a 1-qubit site is "independent";
   - shared inputs used at the same time, 1754–1762: `t1=t2 && a1=a2`, then constants shifted by
     `a*j`.
   The symbol is in "what is left". It has a different value on each trip, so two trips can meet
   where the check says they cannot.

## Search (`gen.py`, logs `gen_tree.log`, `gen2_tree.log`)

Each case is a loop calling `g(F(k), k)` with F one of eight non-affine forms, against the same calls
written out. See the logs for the counts per kind; the summary is in `RESULTS.txt`.

## Guard (`patches/on_head/F_after_E.patch`, `tools/patch_f.py`)

After the callee's walk, if its summary mentions the symbol (ports, private names, windows, record
sites, classical-memory imports/exports, obligations, exact span, case selector), the call is not
kept: the existing fallback (3786) marks the line and the owning loop partitions to single trips,
where the argument is a number and every check is made on real addresses. This is the same condition
rule E uses for table arguments. With the guard both looped forms above are refused with the same
code as the written-out forms.

What stays admitted: an argument that only reaches 0/1 guards (the use the comment at 276–281
describes), because such a use leaves no symbol in the summary.


---

# Fix G: allocation identities of a repeated frame are compared pairwise across trips (finding X0)

Labels: **REPO** = `ftq_vm/ocaml/resource_vm.ml` at 44bedf9f (line numbers of that file).
**PROTOTYPE** = `patches/on_head/G_after_F.patch` (`tools/patch_g.py`). **MEASURED** = run 2026-10-06.
Results are in section 5.

## 1. Mechanism of X0 (REPO)

- `repeat_ports` (1711) turns the ports of one walked trip into the ports of the loop.
- 1735–1742: the trip's private allocation sites are grouped by (register, other symbols, coefficient
  `k` of the loop index). For each group it takes the hull `[a, b)` of the constants and refuses
  `LOOP_PRIVATE_ALIAS` when `|k| < b - a`. That is the only cross-trip test on allocated identities.
- So a group is compared with itself on other trips, and never with another group. `ancilla[2*k]`
  and `ancilla[3*k + 1]` are two groups (k = 2 and k = 3), each injective, and trip 1 of one meets
  trip 2 of the other at `ancilla[4]`.
- Borrowed operands are compared across groups (1800–1810, "stride groups intersect"), but only inside
  `if Z.lt period width` (1745): for trips that overlap in time. Identities need the comparison
  whatever the times, because a retired identity may never be allocated again.
- The parent frame cannot catch it either: it receives the loop's sites as hulls (1818).
- The forms the reviewer found reduce to this: a product of indices or a callee multiplying an
  argument by its own index is split on the inner index (`small-split`), which leaves one site per
  inner trip with its own stride in the outer index; `case` arms are united (`merge_exclusive`, 2178).

## 2. The rule (PROTOTYPE)

At every repeated frame with more than one trip, after the existing group test:

- **Bands.** A band is a group's sites on trip `i`: `k*i + (other symbols) + [a, b)`, width `w = b - a`.
- **Pairs that must be apart on every two distinct trips**:
  - two different bands of allocated identities (`private_names`, which holds every identity the trip
    allocates, returned ones included);
  - a band of allocated identities and a band of `borrowed` inputs or of `consumed` allocations.
- For bands 1 and 2 of one register, `d(i, j) = k2*j - k1*i + (a2 - a1)`; apart iff `d >= w1` or `d <= -w2`.

What is decided, in order:

| Case | Test | Exact? |
|---|---|---|
| same other symbols | the interval of `d` over the box of trips is outside `(-w2, w1)` | sufficient |
| same other symbols, `k1 = k2 != 0` | the integers `t = j - i`, `0 < |t| < trips`, with `-w2 < k*t + (a2-a1) < w1`, by floor and ceiling | exact for the bands |
| same other symbols, `k1 != k2`, at most 65,536 trips | for each trip `i`, the interval of trips `j != i` that meet it, by floor and ceiling | exact for the bands |
| same other symbols, `k1 != k2`, more trips | no value congruent to `a2 - a1` modulo `gcd(k1, k2)` lies in `(-w2, w1)` | sufficient |
| other symbols differ | the two bands' hulls over the whole loop are apart over the region (box, then the triangular refinement) | sufficient |
| other symbols differ through a parameter | assumed, as an `E:` obligation on the hull difference, checked at instantiation (the rule borrowed groups use, 1764–1795) | deferred |

What falls back (never refused here, never assumed):

- A pair not shown apart with the same other symbols, or with `k = 0` on both: the loop raises the
  request "the allocation layout varies with a loop index [this loop]". The loop is halved down to
  single trips (REPO 3604–3611 for `every`; 3355–3370 and `per_trip` 3184 for `step`). Single trips
  are frames of the parent, and the frame checker compares their identities as it does written-out
  statements (REPO 1561–1576: `DOUBLE_ALLOCATION`, `SSA_REALLOCATION`).
- A pair whose shapes differ in enclosing loop indices: the request names those indices, so the
  enclosing loops partition first; with numbers for them the shapes agree and the exact tests apply.
- A loop that cannot be partitioned (more regions than the limit, non-numeric bounds) refuses with
  the request's message.

Bands are hulls: a pair of bands can meet where no two sites do. That is why "not shown apart" is a
fallback and not a refusal.

## 3. Coverage

- **Nested loops.** An inner loop's sites reach the outer frame as hulls over the inner index
  (REPO 1731, `private_hull`): a superset. The outer loop applies the rule to those bands with its own
  index. Inner and outer comparisons are both made, each at its own loop.
- **Calls.** A callee's allocations are in the calling frame's `private_names` (REPO 1579), with the
  caller's index substituted through the arguments. A callee loop that multiplies an argument by its
  own index is split on that index first, giving the X0 shape in the caller.
- **`case` and guard arms.** The united arms' sites are all present in the frame's ports; the rule
  treats each as present on every trip (a superset).
- **Residue classes.** The class arms are merged before `repeat_ports` under the loop's symbol
  (REPO 3469–3480); a site of one class is treated as present on every trip (a superset).
- **Regions of a split loop, and statements in sequence.** Unchanged: each region is an action of the
  parent frame, compared there by hull (conservative, REPO).

## 4. Soundness argument

Let a loop be admitted with G. Take two sites A, B of a trip's frame and two trips `i != j`, with A
an allocated identity.

1. A lies in its band on trip `i`, B in its band on trip `j` (a band is the hull of its group).
2. If the bands are the same group, REPO 1740 gives `|k| >= b - a`: the band's translates do not meet.
3. Otherwise the pair of bands was shown apart for every `i != j` in the region and every value of
   the other symbols in their bounds (box and exact tests quantify over all of them), or the proof
   was deferred to an obligation that is checked before the summary is used, or the loop was not
   kept as one region.
4. So A on trip `i` and B on trip `j` share no qubit. Same-trip pairs are the trip frame's own check.

Hence no identity of one trip is allocated, borrowed or consumed on another trip, which is what the
written-out form's checks (`DOUBLE_ALLOCATION`, `SSA_REALLOCATION`, use after release) require of
cross-trip pairs. Time plays no part, so both the live rule and the retired-identity rule are covered.

Not covered by G: a returned identity that a later trip borrows is legitimate in the written-out
form; G sends such a loop to the exact fallback rather than deciding it (conservative in cost only).

## 5. Results

See `out/RESULTS_G.txt`.

## Addendum 2026-10-06: patches H and I installed

- **H (peak staircase for qubits).** A pipelined loop's peak qubits is bounded by a step curve of trips in flight, retained storage included, instead of `overlap x peak`. Design and tests: `VM_PEAK_STAIRCASE.md`.
- **I (reuse by address translation).** A flat gadget's summary is moved to new arguments only when the formals' regions were apart where it was walked, no operand has a literal address, and no `source` record cell is read. This closes a hole where reuse dropped a fixed-position qubit (wrong admissions) and under-counted classical memory. Design and tests: `VM_REUSE_BY_TRANSLATION.md`.
- **Gate (combined H+I, source sha1 a41392a6…).**
  - 591-listing corpus in four configurations (default and measured services, each with and without `--classical-memory`, with `--report-contracts`): identical to the previous VM.
  - ftq_vm suite: 1,294 passed.
  - GE2021 full listing: RESOURCE_VALIDATED with every figure equal to the previous run; only CPU time changed.
  - The F, G and I reproductions are refused.
- **Independent attack on I (formalrv-92).** 3,550 generated listings per binary and mode showed no difference from `FORMALRV_VM_NO_REUSE=1`; on the previous VM the same generators found 114 differences, 27 of them wrong admissions.
- **Still open:** record readiness across trips and siblings (R1, R2, R3), found by the differential campaign the same day. A fix for R1 and R2 is gated in scratch but not installed; R3 has no fix yet.

## Addendum 2026-10-06 (later): fix R installed, record readiness

- Fix R closes R1 (a trip read a record that a later trip was still decoding) and R2 (a producer between a port's first and last read was ignored). Design: `VM_RECORD_READINESS.md`.
- Gate by its author on the H+I source: corpus 591 x 4 configurations identical; suite 1,294 passed; record generators 6,000 runs with no violation; GE2021 one-call extracts identical.
- Installed by the owner's decision before an independent review; formalrv-92's attack follows.
- **Open:** R3, a call that writes and reads back a record bit that another statement rewrites in between. Witness: `compiler/_scratch/vm-differential-campaign-20261006/finding_R1/R3_call.sysprog`.

## Addendum 2026-10-06 (night): per-instance footprint check installed

- Under `--exact-footprints` only, a gadget's `qubits` contract is now compared with the summary's peak plus the largest union of borrowed sites over every point of the region (enumerated up to 4,096 points), instead of the summed site sizes, which double-counted a block whose position is symbolic. Without the flag nothing changes. Per gadget the report gives `qubits_check` (`per_instance` or `region_sum`) and `qubits_checks` counts. Design and tests by formalrv-92: `VM_PER_INSTANCE_FOOTPRINTS.md`.
- Gate on the tree source with H, I and R (patched sha1 ba1b64d2…): corpus 591 x 4 configurations identical; suite 1,294 passed. formalrv-92's independent review accepted it twice (616 random and built cases, 0 contracts below the true largest instance validated).

## Addendum 2026-10-07: `case` arm times (fix B) installed

- **Defect B (older than this week).** A `case` whose arm is selected by an index absorbed the arm summaries at its start without making their port times relative to it, so record reads and qubit windows landed `start` ns late. It admitted record reads before their decode had ended, and a real `QUBIT_BUSY` conflict. Found by formalrv-92's attack on fix R (`compiler/_scratch/ge2021-gaps-20261002/review_R`).
- **The fix** (formalrv-92's, 11 lines) makes the arms' port times relative to the case's start, as the guard path already did.
- **Gate:**
  - corpus 591 × 4 configurations identical;
  - suite 1,294 passed;
  - GE2021 full listing and the Gidney2025 cold listing (fan7): validated, every figure identical.
- **Still open:** defect A (a read covered by its own frame's write is never compared with other trips or other statements). A fix (A + A2) is gating.

## Addendum 2026-10-08: fix A3 (covered record reads) and bounded `case` installed

- **Fix A3 (defect A, and R3).** A record read that its own frame's write covers now leaves the frame as a port, so other trips of an enclosing loop and other statements of an enclosing frame are compared with it (`check_records`). A loop's reads covered by the previous trip's write leave for every trip (`repeat_reads`, A2). Covered reads leave as ONE coarse port per (register, address shape): the hull of the cells and the window [first read, last read]. A coarser port only widens the comparisons, so it stays sound.
  - Independent attack (formalrv-92): ACCEPT, 0 wrong admissions in 6,000 runs (installed VM before: 374).
  - Known over-refusals: interleaved strided bands, reuse of a band by a later phase, ring buffers, and a cell inside the hull rewritten by an enclosing statement.
- **Bounded `case` (owner decision 2026-10-08).** A `case` whose selector reads a table known only by its bounds has no exact value. Every arm whose label lies in the selector's interval is charged as an alternative; with one reachable arm, that arm is walked as taken, like a guard. This is a sound over-approximation, and it admits the guarded `fuse-fanout` blocks.
- **Gate.**
  - Corpus 591 × 4: identical except one hand-written negative control now refused (`IdleMaintenance/controls/shared_records`, which is meant to be refused).
  - Suite: 1,294 passed.
  - Gidney2025 cold fan7: validated, identical. fan8 (guarded) validated at 2M qubits.
  - Installed by owner decision BEFORE the full GE2021 run finished. That run continues as a post-check. On the installed VM it took 5,304 CPU s; under A3 it had passed 24,000 CPU s without ending, so A3's cost on GE2021 is at least 4.5×. Open performance item.

## Addendum 2026-10-08 (evening): per-node index speedup installed (formalrv-92)

- One cause behind the GE2021 slowdowns: index queries on the other-shape path never excluded anything, so every query folded over whole groups.
- **C1:** busy, write and decode entries become timed indices (issue, end, owner; owners ordered by earliest issue, bucketed by span class).
- **C2:** busy entries that have ended are dropped from the per-start search.
- **C3:** the refined disjointness test reuses memoised terms of the shape difference.
- No result changes. Design and identity argument: `compiler/_scratch/vm-perf-20261008/README.md`. Review ACCEPT, with a brute-force cross-check of about 8M queries and 18M refined tests, 0 mismatches.
- Gate:
  - corpus 591 × 4 identical;
  - suite 1,294 passed;
  - Gidney2025 fan8 audit identical in every figure, 1,521 → 784 CPU s.
- GE2021 reproducers (CPU s):

  | Reproducer | Before | After |
  |---|---|---|
  | qrom | 832 | 176 |
  | modexp m8 | 183 | 47 |
  | IQFT self time at n240 | 421 | 14 |

## Addendum 2026-10-09: skip-arm `case` walked in place (formalrv-cd, owner decision 2026-10-09)

- **What changed.** A `case` whose reachable arms are all bare `skip` but one is walked with that arm
  in place, as taken: the arm's allocations join the enclosing frame's staircase.
  - Before, both labels being reachable, the arm was closed into a frame of alternatives, and its
    peak was reserved over the arm's whole span.
  - The argument is the one already made for a bounded `case` with one reachable arm: `skip` runs
    nothing, so at every instant the arm taken bounds both alternatives.
- **Where it does not apply.** A `case` that is its frame's only statement and whose selector has an
  exact value per point keeps the alternatives path. An enclosing `step` loop then checks each trip
  against the arm it selects (`select`), which an arm walked in place would lose. A targeted test
  of this shape is refused STEP_FIT without the exception.
- **Why it matters.** Gidney2025 fan8 wraps each fused fan-out block in
  `case 1 - (1 - X): 1: <block> 0: skip`. The installed VM gave the same schedule 1,602,223 peak
  qubits; fan7, without the guards, gave 1,324,152. With this rule both give **1,116,399**, the
  remainder being `gidneyCompare`'s two skip-arm cases. Runtime, every service and every operation
  count are unchanged.
- **Gate** (base: installed `9a460e9e`):
  - corpus: 582 listings of `ftq_vm/{listings,fixtures}`, `compiler/{examples,test}` and
    `FormalRV/Examples` (≤ 3 MB) × 4 configurations (default and measured services, each with and
    without `--classical-memory`, all with `--report-contracts`), 2,328 runs identical. No corpus
    listing has a `case`;
  - ftq_vm OCaml-driven test modules (13 modules, 100 tests): identical outcome test by test (the 29
    failures and errors are the same environment failures for base and patched);
  - targeted listings (scratch, D:/formalrv_work/vm-skiparm-20261009/targeted):
    - a skip-arm case beside a parent allocation, with a binder selector and with a bounded table
      selector: refused 6 > 4 before, validated at peak 4 now;
    - the arm alone over capacity: refused by both;
    - two bodied arms and a skip: identical;
    - the sole-statement step-loop case, with both selector kinds: identical;
  - paper listings: GE2021 (8 cases) and CainXu2026 (19 cases) have no skip-arm case, so the rule
    cannot reach them. Gidney2025 fan8 and fan7: 1,116,399, as above.

## Addendum 2026-10-10: an arm walked in place must close its own storage (defect C)

- **Defect C.** Two shortcuts walk one `case` arm in place, as taken: a bounded `case` with one
  reachable arm (`c53f7de1`, 2026-10-08) and a skip-arm `case` (`9dabe3ba`, 2026-10-09). Neither
  applied the check that alternatives (`CASE_RETURNS_STORAGE`) and guards (`GUARD_RETURNS_STORAGE`)
  apply. "The alternative runs nothing, so the arm bounds it" fails when the arm releases or consumes
  the enclosing frame's storage: on the path that does not run the arm, that storage stays allocated.
  Found by a targeted attack on the skip-arm rule (formalrv-3d); the 2026-10-09 gate's corpus has no
  `case`, so it could not see it.
- **Witness.** The parent requests `ancilla[0]`; `case 1 - (1 - T[0]%2): 1: release ancilla[0]`
  (with or without `0: skip`); the parent then requests `ancilla[1]`, on a machine with room for one
  ancilla. With `T=bound[1,0,1]` the installed VM validated it at the machine's capacity. The same
  listing with `T=[0]` is refused `ANCILLA_LEAK` (and needs one qubit more than the machine has);
  with `T=[1]` it validates. Before `9dabe3ba` the skip-arm form was refused `CASE_RETURNS_STORAGE`;
  the one-arm form was admitted since `c53f7de1`.
- **The fix.** The arm is walked once as a closed frame and refused `CASE_RETURNS_STORAGE` when it
  retains storage or returns or consumes the frame's, as alternatives are; then it is walked in place
  as before, so the staircase benefit of `9dabe3ba` is kept. A bounded selector whose interval is the
  arm's single label always runs the arm, and keeps the old behaviour. Regression test:
  `ftq_vm/ocaml/test/cases/bounded_table_inputs.cases`, the seven cases `test_optional_case_arm_storage_transfer_is_not_admitted`.
- **Gate** (base: the merged tree before the fix):
  - corpus 594 listings × 5 configurations: 2,970 identical; random differential cases: 5,436
    identical;
  - the skip-arm targeted listings of 2026-10-09 (7 listings, with and without bounded inputs): 14
    verdict reports byte-identical, including the staircase peaks the skip-arm rule earns;
  - Gidney2025 `PaperMachine_q1M` (the only paper listings with skip-arm cases): every result field
    identical to the recorded `vm_paper_q1M_9dabe3ba.json` (994,486 qubits, same runtime and
    services); CPU 560 s → 614 s, the extra closed walk of each in-place arm.

## Addendum 2026-10-18: record summaries as intervals, and a `case` join's span (user decision 2026-10-18)

Two over-refusals of the Jacinto2026 listing (`FormalRV/Audit/Jacinto2026/Resource/Reports/Validation.md`),
each a widening that a summary made where the walk itself was exact.

- **Record summaries as intervals.** A frame's record reads and writes leave it as ports per
  (register, address shape). A group of more than 4,096 pieces became ONE hull (`rec_pieces`,
  `rec_windows`), and covered reads always did (`rec_windows_coarse`, fix A3). A call whose records
  lie in two frames far apart (a gadget's `.qec` records and its invented ones, `rv_qrec` and `rv_ic`)
  then read, in its port, every cell between them, among them cells a concurrent call writes: the
  "cell inside the hull rewritten by an enclosing statement" over-refusal listed under fix A3. In
  Jacinto2026's coset initialiser, round 0's late measurement `c[rv_ic + 1892]` lies inside round 1's
  hull and was refused `RECORD_NOT_READY`. Now such a group becomes at most 16 intervals
  (`cluster_pieces`): the pieces sorted, overlapping or touching ones united, and the smallest gaps
  closed until 16 remain. Each interval holds every cell of its pieces and the widest time window of
  them, so it only widens the pieces, as the single hull did; it is that hull without its largest
  empty stretches. Fixtures: `call_record_frames_apart.c.sysprog` (validated; refused before) and
  `.v` (the late write on a cell the next call reads: refused `RECORD_NOT_READY`, as before).
- **A `case` join's span.** A `case` whose selector is exact at every point and that is its frame's
  only statement is joined (`joined`): its span ran from the earliest arm's start. A `skip` arm walks
  to a summary at its frame's time 0, so the join, and a loop whose body it is, were placed at the
  frame's base: a loop of such trips, each exactly one period long, was charged as if every trip began
  at its base, and its trips as overlapping. In Jacinto2026's phase lookup that doubled the peak of
  `jcUnlookup` (119,138 measured against the derived contract 70,956). Now the span is that of the arms
  that do something (an operation, a call, a loop, or a peak); an empty arm's span is 0; when every
  arm is empty the span is theirs, as before. An empty arm holds nothing and takes no time, so only
  idle time leaves the span. Fixtures: `loop_case_skip_arm.c.sysprog` (peak 6; 10 before) and
  `loop_case_skip_arm_overlap.c.sysprog` (the arm's span longer than the period: peak 10, as before).
- **Gate** (base: the tree's VM before the change, built from `b2e1ff91`):
  - `vm_equiv` over the repository's listings up to 3 MiB, 624 listings × 5 configurations: 3,110
    pairs identical; the 10 that differ are the two new `.c` fixtures in each configuration, as
    intended;
  - the VM suite (`dune test` in `ftq_vm/ocaml`): 3,263 rows and cases, 0 failures; `tail_loops`,
    `wires_differ` and `machine points` unchanged;
  - GidneyEkera2021's paper point re-executed: every field identical to the recorded verdict apart
    from `cpu_seconds` (660 → 444 s), the VM source hash and paths;
  - GidneyEkera2021's 60 sensitivity verdicts re-executed (`--json --require-specs`, 3 h 10 min at 3
    in parallel): all 60 identical apart from `cpu_seconds` and paths. The 61 stored `vm.json` were
    then rewritten with the new runs' output, their stored path strings kept, so that their
    `provenance.vm_source_sha1` names this VM; `scripts/check_audit_layout.py` passes (61 verdicts
    consistent), and `point_folder verify --rerun` passes at level 3 for the paper point and
    `decoders_10000`.

## Addendum 2026-10-18 (2): an operator with no closed form is a nonaffine operand (user decision 2026-10-18)

The symbolic evaluator (`seval`) gives a power a closed form only for a fixed exponent, and a
quotient or remainder only for a fixed positive divisor. Any other such operator refused with
"symbolic operator ^ has no closed form here", a reason no loop rule takes: the walk ended there
although cutting the loop that moves the operand would have fixed it. Found on Jacinto2026's
unary iteration, `case 1 − (1 − (t + 1) % 2^(k + 1))` under `for k < hq − 1` (4 trips at the
paper's window, 1 at the small point), and general to any power or remainder of a loop index.

- **The rule.** Such an operator is now refused as a nonaffine operand on the symbols of its
  exponent or divisor (`refuse_on_params`, the form every other nonaffine operand has). The loop
  that owns one of them cuts its range until the operand is fixed, down to exact trips (the
  existing exact split, nothing merged, widened or sampled), and a parametric walk that owns a
  parameter among them keeps it at the caller's values. With no symbol to name the refusal is as
  before.
- **Why it is sound.** No new value is computed: the refusal is the same, only named, and every
  rule that takes it was already sound for any nonaffine operand (each region or trip is walked
  again with every check, exact in the symbol it fixes).
- **Fixtures.** `loop_power_selector.c.sysprog` (a selector `(t + 1) % 2^(k + 1)` under a loop over
  k: validated, peak 3, 31,200 ns; refused before), `loop_power_selector_formal.c.sysprog` (the same
  under a loop bound that is a gadget formal: validated at its declared 32,000 ns; refused before),
  `loop_power_selector.v.sysprog` (two selected trips holding one ancilla at once:
  `DOUBLE_ALLOCATION`, found on the split; before, the operator's refusal hid it).
- **Gate** (base: the VM of commit 2fbb4a7c):
  - `vm_equiv` over the repository's listings up to 3 MiB, 627 listings × 5 configurations:
    3,120 pairs identical, the 15 that differ are the three new fixtures in each configuration,
    as intended; no work counter changed;
  - the VM suite: 3,266 rows and cases, 0 failures;
  - GidneyEkera2021's 61 stored verdicts re-executed (5 h 50 min, two at a time): every verdict
    the same up to its CPU time and the VM source hash (57 validated, the 4 recorded
    `CAPACITY_NOT_ADMITTED` refusals refused as recorded); the 61 `vm.json` refreshed to this VM,
    and `point_folder verify` passes on all 61.
