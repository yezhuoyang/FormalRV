# Declared trip clocks, listing tables, and synthesized rotations (2026-09-28)

Owner decisions (2026-09-28): loops whose per-trip cost depends on the loop variable are summed
symbolically, never by unrolling or per-trip splitting, "even in the VM"; the sum is a **declared trip
clock** (the program declares WHEN, the machine HOW LONG, the VM checks — `SYSTEM_LAYER_DESIGN.md`
§1.4); a synthesized rotation keeps the certified word's **exact item order** at the system layer; the
loop-peeling version of rotation synthesis is replaced by this design.

## 1. `.sysprog` additions (general)

**Listing tables.** `table NAME = [n0, n1, ...]` at top level declares a constant table of naturals
the compiler derived (certified word codes, per-depth durations, their prefix sums). Reads use the
existing `NAME[index]` syntax; an index outside the table refuses (`TABLE_BOUNDS`). Execution inputs
(`--inputs`) remain the place for the *program's* data; listing tables are the *compiler's* derived
constants and are part of the listing it signs off.

**Declared trip clock.** `for lo <= v < hi step S ns:` — trip `v+1` starts `S` after trip `v`
(`S` an expression in `v`, parameters and tables), so trip `v` starts at the clock
`C(v) = sum over lo <= w < v of S(w)`; body timestamps are relative to the trip's start, as now.
`every P ns` is the constant step. The compiler, as the scheduler, declares `S` (typically a read of
a listing table of spans); the VM does not derive it.

**Case dispatch.** `case E:` with arms `n:` (natural literals, each owning its indented body): exactly
the arm whose literal equals `E` runs, or none. Used for the exact-order word walk.

## 2. VM obligations and summaries

- **Fit (checked):** trips do not overlap: for every `v` in `[lo, hi)`, `S(v) >= width(v)`, where
  `width(v)` is trip `v`'s span. Discharged symbolically: when
  both sides are the same table atom (the usual case — the clock step and the callee span read the
  same per-depth table) it is syntactic; otherwise by a range minimum of the difference over the
  table's domain. Never by walking trips.
- **Horizon:** `sum over lo <= v < hi-1 of S(v) + width(hi-1)`, evaluated symbolically.
- **Peak and services:** trips are serial, so overlap is 1: the maximum over trips, by range-maximum
  queries on tables (sparse tables built once per table), not by splitting the loop.
- **Expressions:** affine terms plus table atoms `T[affine]`; interval evaluation of a table atom over
  a symbol's range uses range min/max of the table over the image of the index. This replaces the
  bisection of "nonuniform table reads" for clocked loops.
- **Timing bases (after a variable-length statement):** a statement whose span varies with a loop
  symbol (a call with a table-driven span, a step loop, a loop with a varying last trip) ends at a
  symbolic time `B`. Later statements are declared at `B + c` for a constant `c >= 0` (gaps and
  parallel work are allowed) and are laid out at `B`'s upper bound `+ c`. They all move together, so
  their order, overlaps and gaps are exact. Loops, guards and `case` blocks after `B` inherit it:
  their bodies are declared from `B` too. `B` becomes a base only if every earlier statement has
  provably ended by `B` at every point of the region; otherwise the frame's span is only bounded
  and no start may be declared from that end. Bases form a stack, newest first, with the frame's own
  clock (0 at 0) at the bottom: a statement may be declared from an older base (for example work
  beside the variable-length statement, listed after it in time order) when it provably ends by the
  next newer base. Anything else refuses with `CHAIN`: an offset that varies or is negative, a fixed
  time that may overlap work declared from a newer base, a loop body declared at fixed times after a
  base. (The earlier single-chain rule accepted `A` at a fixed time beside a variable-length `V` and
  a statement declared from `V`'s end, laid out after `V`'s longest span even where `A` still ran:
  an overlap the layout could hide. The base condition closes that.)

## 3. Synthesized rotations (`FORMALRV_SYNTH_ROTATIONS=1`)

- `ppmrot` stays symbolic in depth through `.qppm` and `.qec`; its meaning is the `ctPolicy` block
  (CliffordTPolicy.lean, `SynthCert`). No loop peeling.
- The `.qppm` pass adds one **item gadget** per (π/8 or π/4, sign, axis shape): the ppmc template at
  site 0 / record 0 (the Lean `blockBody` template).
- R2 lowers a `ppmrot` of depth `e` to `call synthRot<sign><shape>(e, wires...)`, a system gadget whose
  body walks the certified word in its **exact order**:
  `for 0 <= j < synthLen[e] step synthSpan[synthStart[e] + j] ns:` whose body is
  `case synthCode[synthStart[e] + j]:` with one arm per item class calling that item's gadget.
  Listing tables: `synthCode` (the word codes of `CliffordTCerts.lean`, flattened), `synthStart`,
  `synthLen`, `synthSpan` (each item's span along the words, from the machine), and
  `synthDur` (per-depth word span) for the call's declared span.
- An enclosing loop whose trip holds such calls (the IQFT's `u` loop) gets a declared clock from the
  prefix sums of `synthDur` over depth.
- As implemented (scratch tree, 2026-09-28): items are `.qppm` gadgets `synthItem<shape><code>`
  (codes in the certified words: 2-7 about the axis, 10-11 about Q, 20-21 about iQP, so at most
  ten per shape, shared by both signs); R1 passes requests through; R2 builds
  `synthRot<n|p><shape>(e, w.., rv_synbase, rv_pabase)` once and registers it like any lowered
  callee. Frames: every call reserves the frames of the longest word, and position j's item uses
  constant strides of them (physical ancillas, R2 bits, then records above all positions' bits),
  so the depth occurs only in table reads and the VM lifts it to one symbol. The items' R1-level
  ancilla bases are dead at the system layer (checked; an item that used them is refused). Depth
  tables are padded with zeros to 65,536 depths, the source's own convention for its per-depth
  inputs (`tSynth` has 3,043 entries, zero past depth 32); a deeper request is refused by the
  table bounds. A declared table tail would say this without padding, but it is new syntax.
- Findings while building it: an item's span depends on its data patch's position under the
  default idle model (the count of other patches idling during its surgery; constant over valid
  positions but not syntactically) and is literal under background maintenance; v1's straight-line
  blocks let magic prefetching request every magic state of a word at once (92 for a depth-4
  word, above a 28-factory machine), while v2 runs items strictly in word order.

## 4. Evidence required before use

Clocked loops against the literal listing (same program with every trip written out) on small cases;
the word loop against the grounded word; the ftq_vm literal oracle extended to `table` and `at`;
corpus differential unchanged for listings without the new forms.

## 5. Engine stages (owner: "engine first"; GE2021 is measured only when no loop is split per trip)

1. Listing tables, `step` loops, `case` dispatch; table atoms (a table read at a symbolic index kept
   as a term) where spans and steps are evaluated; fit checked with atoms cancelling.
2. Sums of table atoms over a loop by prefix sums (strided for index coefficients other than +-1);
   maxima by range-maximum queries.
3. `floor`/`mod` of affine indices split exactly at their breakpoints (the number of pieces is the
   number of jumps, not the number of trips), replacing per-trip splitting.
4. Symbolic summaries: a frame's horizon and counts are expressions in the enclosing loop symbols
   and call arguments, summed by the enclosing loop with stages 2-3.

### Status

- 2026-09-28: the summation algebra exists as `compiler/_scratch/vm_bigint/v44/symsum.ml`
  (polynomials over loop symbols, table reads and floors with rational coefficients; Faulhaber sums;
  strided prefix-sum tables; exact piecewise floors; interval bounds). `symsum_test.ml`: 8031 closed
  forms equal brute-force sums, among them nested IQFT-shaped sums and the paper point itself
  (`wExp = 5`, `nA = 2026`, 606 windows: one closed form equals the 2,562,935-term sum). Not yet
  wired into the VM (stages 1 and 4 remain), R2 or the rotation pass.
- 2026-09-28 (later): stage 1 is in the scratch VM v44 (`compiler/_scratch/vm_bigint/v44`): listing
  tables, sums in expressions, `step` loops, chains of symbolic starts, symbolic call spans, `case`
  dispatch, table-only call arguments lifted to one symbol, and relational bounds for triangular
  loops (a step loop's variable is bounded by expressions in the enclosing variables). Checked
  against written-out listings: step loops (261 cases), chains (153), case dispatch (152), the IQFT
  window nest with an exact-order word walk (40); at the paper point (606 windows, wExp = 5,
  nA = 2026) the 2,562,935 synthesized-rotation calls give the exact total in 0.1 s over 15 nodes.
- 2026-09-28 (later): chains became timing bases (§2). Checked against written-out listings in
  216 cases (gaps, parallel work declared from an older base, `every` loops, `case` blocks and step
  loops after a base, parallel variable-length calls) plus 6 refusal controls; the earlier suites
  are unchanged.
- 2026-09-28 (later): compiler side, in a scratch tree (`compiler/_scratch/clock`, patch scripts
  `patch_gexpr.py`, `patch_sys_ast.py`, `patch_rules2.py`, `patch_system.py`, replayable on main):
  bounded sums in time expressions (every index utility has a `Sum` arm; the binder shadows),
  `case` in the system AST (every walker), listing tables printed from a registry, and
  `FORMALRV_DECLARED_STEPS=1`: a serial loop whose trip period mentions its binder is emitted with
  that exact period as `step`, the clock after it being the sum of the steps (anything the VM
  cannot sum keeps the widest trip's pitch). VM additions for it: an `every` loop whose trip count
  moves with a step loop's variable is summed as `step P` (an upper bound of its horizon, and the
  clock R2 charges); relational intervals evaluate feasible points where a range may be empty; a
  timestamp constant over its region is fixed. End to end (60 random nests, oracle = the emitted
  listing written out): 0 mismatches; runtimes 1.11x-4.67x shorter than the widest-trip pitch.
  Open: `j % n` addresses inside a step loop (a step loop is not split into address regions).
- 2026-09-28 (later): VM steps J-M, found by running the synthesized-rotation listings:
  J: a `case` is charged only for the arms its selector takes at the region's feasible points
  (before, every arm's services were maxed in, so a word walk paid for items its words never
  use); K: a truncated subtraction whose sign changes over the region, when its difference is in
  one loop symbol, becomes the difference times an exact floor indicator (affine: one breakpoint
  in closed form; otherwise the sign is evaluated at each point of the symbol's range, at most a
  million, and the indicator is a sum of exact steps), so R2's brackets and exact maxima stay
  summable (engine stage 3, first case); L: a step loop whose body cannot be summarized with a
  symbolic index (addresses non-affine in it) is walked trip by trip when its bounds and steps
  are numbers (at most 4096 trips), at the declared step offsets and holding the declared horizon
  (the region fallback `every` loops already have, for addresses; timing is still the steps);
  M: a call's reservations are clipped to its declared span, which the pointwise span check
  guarantees (a word walk over a lifted depth range reserved its wire for a loose summed horizon
  and the next call on that wire was refused). Checked against written-out listings (120 cases).
- Rotation synthesis v2 against v1 (loops peeled into literal-depth blocks, same flags, measured
  services): identical runtime, peak and every service on four loop programs; on a triangular
  nest v2 is shorter only because of declared steps (v1's compiler has none).
- 2026-09-28, GE2021 at the paper point (post-A.2 source; scratch compiler with synthesis v2 and
  declared steps; VM v44o; loose-capacity machine; measured services): the whole program compiles
  (491 s). The IQFT alone (the program reduced to its `gIdealIQFT` call) VALIDATES: 3.581 h
  (12,892,442,345,535 ns), equal to a hand sum of the word durations over every (p, u) pair plus
  exactly 301,665 ns per exponent bit. 89,940 (p, u) pairs have a certified word (depth <= 32), so
  269,820 synthesized rotations; the other requests are past depth 32 and empty. One factory is
  used (items run in word order); 56 M summary nodes, 2,319 s CPU. The IQFT's outer loop over the
  3,029 exponent bits is walked trip by trip (step L): the reading gadget's bounds hold
  floor(m*wExp/nA) with m a formal bound to the loop index, which the affine argument analysis
  does not carry into the callee.
- Not measured: the whole program. Its QROM lookup (`unaryQROMSegCoh`) gets no parametric summary
  reuse under the general flag set (frozen v42 shows the same profile on the flag-off listing),
  and a run passed 165 M nodes in 95 minutes still inside it; per the scalability rule this is
  reported, not chased. The paper's system machine refuses the listing at load: the data register
  alone is 32,455,809 physical qubits (44,521 patches x 729) against 22,325,184.
- 2026-09-28 (evening): VM steps O-Y, found by profiling the whole GE2021 program (scripts
  `stage_o.py` ... `stage_y2.py` in `compiler/_scratch/vm_bigint/v44`; full source diff
  `stages_p_to_u.diff` and later backups `resource_vm.pre_*.ml`). All concern parametric call
  summaries (a callee walked once with some formals as symbols, then instantiated per call) and
  loop partitions:
  - O, Q, V: two record bands, two qubit bands, or two operands of one instruction whose bases
    differ only through parameters were refused as possibly overlapping; they are now assumed
    disjoint and carried as obligations "d avoids (-w2, w1)", checked when the summary is
    instantiated (a failed check walks that call exactly, which then decides).
  - R: those obligations are kept as the exact union of their forbidden intervals per shape (the
    GE2021 multiplier summaries carried 110,000-137,000 of them; now under 1,000).
  - O2, P, P2, S: a parameter that multiplies a loop index, or decides the sign of a truncated
    subtraction, is named in the refusal and kept concrete for that gadget (the walk retries
    with the others); a partition request on an enclosing loop's index goes to that loop instead
    of disabling parametric walks of the callee.
  - U, U2, U3: a remainder (k*m + c) mod M with a short period partitions the owning loop by
    residue class: the body is walked once per class with the index known modulo M, the classes
    merged as exclusive alternatives (a `case`'s rule), the loop end taken per class. GE2021's
    multiplication loop selects its accumulator by m%2; before, every block of two
    multiplications was walked separately.
  - X, X2, X3: a `step` loop with numeric bounds splits into consecutive step loops (the next
    starting after the exact sum of the steps before it) where `every` loops split into regions;
    if a split region is refused by an interval check (a triangular frame's hull is not an
    affine band with a constant count) the loop is walked trip by trip as before.
  - X7 (2026-10-19, found by the Jacinto2026 and Zhou2025 paper points, whose exponent-window
    loops of 605 and 1009 trips were walked trip by trip): a range split asked of one residue
    class of a `step` loop (a quotient of the index, or the sign of a truncated subtraction in
    it, changes inside the class) cuts the loop's region at that trip for every class, as the
    `every` loop already did (`residue-range-split`); each part is walked again from the plain
    index and placed after the exact sum of the steps before it. Before, the request was not
    recognized as the loop's own and the whole loop fell back to trip by trip. Case
    `range_split_inside_a_residue_class.step_loop` (15 nodes walked instead of 610) and two
    refusals in its last part.
  - X8 (2026-10-19, the same two loops): a `step` loop whose only refusal is that its step sum
    has no closed form (a table read at a table-valued index, as the synthesized rotation lengths
    of a semiclassical readout are) was walked trip by trip up to 4096 trips. Each trip's records
    and frames stay in the enclosing frame until it ends, so the walk grew without bound (93 GB
    after 18 hours on Jacinto2026's 605 windows of a multiplication each). Now only a loop of at
    most 64 trips (`step_walk_trips`) is walked trip by trip; a longer one has its body walked
    once, symbolically in its index, and its steps summed one number per trip, the rule that
    regions of a split loop already used. The horizon is the same exact sum.
  - X9 (2026-10-19, the same two loops): inside the first windows the readout's rotation loop
    runs min(x, 31) trips, x moving with the window index. Its step sum has no closed form and
    its bounds are not numbers there, and a split readout region's horizon still moves with the
    window index; both refused with a reason that named no loop, so the window loop, which did
    not recognize it as its own, fell back to trip by trip. Both now name the enclosing loop
    indices their bounds or horizon move with ("varies with a loop index [...]"), and that loop
    halves its region (the existing rule for such a refusal) down to regions where they are
    numbers. Cases `inner_count_moves_with_the_window*` (35, 66 and 105 nodes walked instead of
    199, 268 and 352).
  - X10 (with X9): a step fit decided over a region (a trip width that is not exact is taken at
    its maximum over the region, its step at its minimum) halves the region, as an ownership
    refusal does (F6); single trips are walked with the index's number, where a real misfit is
    refused again (case `...readout_tail.short_step`). The instruction count stays an upper
    bound and can be looser than trip by trip, since a trip count that varies over a region is
    charged at its maximum there (4182 against 3198 trip by trip, 3160 written out, in
    `...readout_tail`); runtime and qubits are unchanged in every case. Found on the way: the end
    of a `step` loop whose step does not read its index is the sum of its steps in the symbolic
    form and the end of its last trip once it is read as `every` (step SE), so the same trip can
    fit its enclosing step in one walk and not in the other; the case's misfit is chosen to be
    one under both.
  - X11, Proto F7 (2026-10-19, user decision: "VM: prefix-sum tables"): a sum with no closed
    form whose term depends on its index alone (a table read at a table-valued index, as
    Σ s < synthLen[k] . synthCode[s + synthStart[k]] summed over k is) is the difference of
    two reads of that term's prefix sum table, a derived table computed once from the term's
    exact values (`Symsum.prefix_sum`, at most 10^6 entries). The caller gives the integer
    bounds of the sum's limits (`sum_range`, from the region's bounds), and the table covers
    them. The term is read with its index shifted to a canonical origin (the least c of its
    table indices v + c), so the same sum written as a loop `1 <= d < n + 1` over T(d + 1) and
    as `Σ t < n . T(t + 2)` reads one table and the two cancel in a step fit or a chain. A read
    of such a table at an index affine in an enclosing index sums again in closed form (the
    strided prefix rule), so a readout whose length moves with the window index no longer
    stops the window loop's closed-form horizon. Not used for a loop of at most
    `step_walk_trips` trips with numeric bounds, whose trips keep their exact walk one by one
    (case `a_step_loop_walked_trip_by_trip_has_exact_trips`, Gidney2025's `gGradientPrep`).
  - X12 (2026-10-19): the affine evaluator reads a product factor by factor from the left, as
    before, with its constant factors folded together; a constant factor 0 makes the product 0.
    The compiler prints guarded terms as 42823*(i*m*wExp*(1 - (1 - (1 - nA)))*tablemax(...)),
    whose guard is 0 for nA > 1: the two loop indices met first and were refused as nonlinear,
    240 times in the Zhou2025 readout, each refusal cutting the window loop further. Where two
    varying factors remain, the refusal is the one before (case
    `a_guard_factor_zero_ends_a_product`; FORMALRV_VM_NO_PRODUCT_ZERO=1 restores the old order).
  - X13 (2026-10-19): the polynomial evaluator takes a quotient or remainder by a constant at
    its value where one value holds over the whole region (the affine evaluator's rule for a
    constant quotient): (3m + i) % 2026 is 3m + i before the remainder wraps, and a sum over i
    of it then has a closed form, where the floor kept as an atom had none ("floor argument is
    not affine"). FORMALRV_VM_NO_FLOOR_CONSTANT=1 keeps the atom.
  - X14 (2026-10-19): a table read whose index moves with several loop indices and whose
    entries are not uniform over the index's range asks for a split of the index with the
    smallest remaining range, as a truncated subtraction in several indices does; before, it
    refused with a reason that named no loop, and the enclosing loop fell back to trip by trip.
    On the reduced Zhou2025 listing (its window loop without the multiplication) X7-X14 leave
    the 1009 windows cut only around the first windows and the wrap of x mod nA (71 regions,
    the cuts asked at windows 1-10 and 678-686), with the verdict's runtime and qubits as trip
    by trip.
  - X15 (2026-10-19): alternatives merged as exclusive (the residue classes of a loop index, one
    of which runs on a trip) keep an exact span where every alternative starts at one time and
    has one exact span, which is then each trip's; before, the merge always gave the largest
    span as a number. Jacinto2026's window loop is walked per class of m mod 2 (the accumulator
    it selects); its trip width equals its declared step at every window (both constant +
    1000*m ns), so the number failed the step fit on any region of two windows or more, and the
    halving of X10 went down to single windows. FORMALRV_VM_NO_MERGE_EXACT=1 drops the span.
  - With X7-X15 the paper points run in minutes: Jacinto2026's 605 windows are walked in the
    regions the first windows and the wrap of x mod nA ask for (windows 0-6, 405-411 apart,
    7-404 and 412-604 each one region), RESOURCE_VALIDATED in 1,014 s and 13.5 GB; Zhou2025's
    1009 windows likewise (0-10, 676-686 apart), in 1,713 s and 11.9 GB. The VM before them
    walked those loops trip by trip and kept every trip's records: 93 GB and no verdict after
    18 hours.
  - Gate of X7-X15 and Proto F7 (base: the VM of commit 75c58b9f): `vm_equiv` over the
    repository's listings up to 3 MiB, 627 listings × 6 configurations, 3,762 pairs identical, no
    work counter changed; `check_perf_equivalence.py vm-random`, 0 of 5,436 runs differ; the VM
    suite, 3,274 rows and cases with the new ones, 0 failures; GidneyEkera2021's 61 stored
    verdicts re-executed, every verdict the same up to its CPU time and the VM source hashes (57
    validated, the 4 recorded `CAPACITY_NOT_ADMITTED` refusals refused as recorded; 34,187 cpu
    seconds against 39,889), the 61 `vm.json` refreshed to this VM.
  - Y, Y2: disjointness and containment of bands consult the triangular (relational) bounds when
    the box cannot decide; a monotone bound takes each extreme at its own endpoint.
  - X4-X6: a parameter's refusal passes through a step loop's trip-by-trip fallback to the
    parametric walk that owns it; a step loop whose trip count may be negative over a region asks
    the owning loop to partition; an `every` loop is summed as `step P` only where its count is
    nonnegative over the region (otherwise the `every` path splits the enclosing loop exactly at
    the truncated subtractions' sign changes).
  - Z, Z2 (found by the first whole-program run, which refused DOUBLE_ALLOCATION on the
    418-window step loop): the new in-frame retries (residue classes falling back to blocks, a
    split step loop falling back to trip by trip) restored only the top-level action list, so
    regions absorbed by the abandoned attempt stayed in the frame (their private frames collided
    with the retry's; their events and finish times could only inflate the bounds). The frame
    state is now snapshotted before each such attempt and restored before the retry (Z2). And at
    one instant and one source line the earlier-absorbed action's finish precedes the later one's
    start, the half-open rule the checker uses elsewhere (Z).
  - Y3, Y4, X7 (found by the periodic diagnostic `FORMALRV_VM_DIAG_EVERY`, which showed the
    multiply-add frame check stalled): step Y's relational refinement ran on every band
    comparison of the frame index (196 million in 300 cpu seconds); it now runs only on a
    candidate about to refuse (Y4; memoized per shape, Y3), the hot scans using the box as
    before step Y. And a one-trip step-loop region binds its index to the number (X7): with the
    symbol, the window k = 204 where two clamped factors are both nonnegative looked nonlinear
    and sent all 418 windows trip by trip. With these, the whole modular exponentiation of the
    synthesized, declared-steps GE2021 listing validates in about 33 cpu seconds.
  - Remaining trip-by-trip walks (all bounded, all sound): a step loop over a region of more than
    32 trips with a product of two loop-dependent values; a split step-loop region refused by an
    interval check (triangular ancilla frames: the IQFT reading gadget); sums the summation
    algebra cannot close (nested floors such as (p/K) mod 3).
  Frozen `resource_vm_v44w.exe` (sha256 in `v44w.sha256`; source diff from before step P in
  `stages_p_to_x6.diff`). Corpus under `--validate-resources`: every verdict and resource figure
  equal to v44o; 32 programs differ only in node or cache counters.
  Checked: every earlier suite unchanged; new `test_param_disjoint.py` (parametric vs exact walks
  under `--validate-resources`, 300 cases with every refusal kind), `test_residue.py` (240 cases
  against written-out listings, `every` and `step`), `test_step_split.py` (120 cases);
  corpus under `--validate-resources` 640/645 identical, the other 5 differing only in cache and
  node counters. GE2021, flag-off listing: the whole modular exponentiation validates in about
  35 s CPU (before: no parametric reuse of the QROM, hours).
- 2026-09-28 (night), GE2021 WHOLE PROGRAM at the paper point (post-A.2 source, synthesized
  rotations, declared steps, general flags; loose-capacity machine keeping the paper board's
  latencies, 28 factories and decoder bandwidth; VM `resource_vm_v44za.exe`, measured services):
  RESOURCE_VALIDATED in 781 cpu seconds (30.2 M summary nodes). Runtime upper bound
  165,177,651,233,675,843 ns (5.23 years, 5,735x the paper's 8 h); peak 70,463,765 physical
  qubits (initial data 32,455,809); 28 factories, 48,105 decoders, 35.1 M parallel gates. The paper
  system machine still refuses at load (data register 32,455,809 > 22,325,184).
  Breakdown (VM call trace): runway preparation 2 x 463 s, IQFT 3.58 h, and the modular
  exponentiation all the rest: 506,616 windows (606 multiplications x 2 multiply-adds x 418) at
  326 s each, of which 323.8 s is `ge2021UnlookPhaseup` (99.31% of the runtime). Its source
  (`GE2021.shared.prog`) applies one guarded `maskedPhaseFlips` CZ grid per output bit
  (W = 2048 passes of up to 2^(kL+kH) = 1,024 CZs, each pass 157.7 ms serial); the CZs are diagonal
  and commute, so the paper's measurement-based unlookup applies one grid whose mask is the XOR
  of the measured bits' columns. With one grid per window the same listing would take about
  1.22e15 ns (14.1 days, 42x the paper), in line with the earlier best configuration (1.138e15).
  The grid itself is emitted serially (1,024 CZs at 154 us); a bipartite CZ grid needs only 32
  layers. Both are gaps of our program and compilation, not of the paper; the .prog is owned by
  the GE2021 lane (reported, not edited).
- 2026-09-29, the two approved changes measured (same frozen compiler flags, loose-capacity
  machine, VM with the source record register; scratch sources in `compiler/_scratch/unlookup`).
  A recompile of the unchanged source with the same compiler is byte-identical to the listing
  measured at 5.23 years, so the differences are the changes alone.
  - XOR-combined unlookup fixup (`docs/design/RECORD_PARITY_GUARD.md` §3, `maskedPhaseParity`):
    RESOURCE_VALIDATED, 1,592,380,438,044,603 ns (18.4 days; 104x faster), peak unchanged
    (70,463,765).
  - plus `--opt grid-layers` (the CZ grid in 32 serial layers of parallel rows): 1,515,079,068,954,603
    ns (17.5 days; 109x), the expected 153 ms saved per window.
  - What remains per window (about 3.0 s): the lookup's fan-out writes (~1.87 s), the unlookup's
    measurement loop, still one output bit at a time in R2 (~0.73 s), the runway add (~0.22 s).
  The canonical `.prog` and its Lean side are not yet changed (the Lean parity guard needs a new
  `Circ` constructor and a `.qppm` parity step; see RECORD_PARITY_GUARD.md §7).
  - PROVISIONAL (found 2026-09-29 by formalrv-11): both listings were compiled with
    `FORMALRV_STREAM_DECODE`, so all 274 decodes are `decode_syndrome … streamed` with no
    `window_ns`, on a machine with no `maintenance_round`. Under the VM's streamed rule such a
    decode lasts exactly `decoder_latency_ns` (10 us) whatever its bits, and holds a decoder only
    for that latency. The reaction time is therefore the paper's assumption, not derived from
    decoder count, bandwidth, syndrome size and queueing. Both figures stand only until the
    streamed rule requires an input window and holds the decoder over it, and GE2021 is rerun.

- 2026-09-29 (evening), which GE2021 figure counts. Every R2 figure in this file (5.23 years, 18.4
  days, 17.5 days, and the paper-machine row below) was compiled with `--local-checks`,
  `FORMALRV_STANDARD_ROUND` and `FORMALRV_LOCAL_ENCODER`. Those paths leave some two-qubit gates
  without a route. The owner's decision of 2026-09-28 (`.qec -> .sysprog` staged compiler) is that
  every CNOT, CZ and CY is covered by a live route, with no locality exemption. The R2 rows are
  therefore not admissible audit figures; they are kept as the comparison with R2's model.
  - The admissible figures come from formalrv-11's staged compiler: every two-qubit gate routed, the
    paper machine's factory contracts, the one-zone source, scheduled within every machine service.
    - Plain CCZ, 1000 ns routes: 246.2 days.
    - AutoCCZ: 193.8 days.
    - AutoCCZ, 100 ns routes and layered rounds: 127.3 days (382x the paper's 8 h).
  - The VM run that admits the last listing is in progress (`compiler/_scratch/sysc/final`).
- 2026-09-29, GE2021 fits the paper's system machine. The listing is compiled from the combined
  GE2021 source switch staged by formalrv-3c: one address zone, the parity unlookup, and
  `maskedPhaseFlips` removed (`compiler/_scratch/ge2021-onezone-20260929`). It used the same
  frozen compiler and flags as the 17.5-day row, the paper point with expWire=6462, ctrl=9492,
  cb=9493, and the canonical VM with `FORMALRV_VM_ACTUAL_SERVICES=1` and
  `FORMALRV_VM_STRUCTURE_LIMIT=4000000000`.
  - On the paper board machine (`compiler/_scratch/onezone_parity/grid/vm_paper.json`) it is
    RESOURCE_VALIDATED. Each figure is followed by the machine's limit:
    - initial data 6,920,397, down from 32,455,809, which was refused at load;
    - peak 19,427,969 (22,325,184);
    - decoders 13,077 (14,238);
    - parallel gates 9,622,424 (10,365,264);
    - classical bandwidth 19,040,112 bits/us (20,730,528);
    - ancilla bandwidth 28,956,368 qubits/us (41,461,056);
    - factories 28 (28).
  - The runtime, 1,515,079,068,954,603 ns (17.5 days), equals the loose-machine row: the one-zone
    change affects space only.
  - Cause of the old refusal: 35,112 of the 44,521 data patches were 418 per-window lookup
    address zones, used strictly in sequence and returned to |0>.
  - The runtime does not depend on the streamed-decode rule. formalrv-11 recompiled the same `.qec`
    without `FORMALRV_STREAM_DECODE` (`compiler/_scratch/sysc/r2_nostream`): every decode is then
    a batch decode charged its input transfer and latency. The VM result is identical to the digit
    (1,515,079,068,954,603 ns; peak 19,427,969). The decodes are off the critical path.
  - Conditional reads wait for their decode. In each output-bit step of `ge2021UnlookPhaseup`, the
    parity that forms the bit's logical outcome reads its records at 358,290 ns, after their decode
    completes at 357,740 ns. The VM refuses an earlier read (RECORD_UNDECODED) wherever a decode of
    the record exists.
  - Where the time goes: `Resource/Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md` (formalrv-11).
  - With the canonical compiler (20:43, after the grid-layers and streamed-decode ports) the same
    recipe gives a different program, because canonical R1 now honours `FORMALRV_AUTOCCZ=1`; the
    frozen compiler ignored it. Results are in `compiler/_scratch/port_final/ge/`.
    - Without that flag, the canonical listing equals the frozen one: VALIDATED on the paper machine,
      17.54 days.
    - With AutoCCZ it runs 1,205,374,428,363,139 ns (13.95 days) on the loose machine: 8 fused CCZ
      sites become AutoCCZ states, and the Cuccaro MAJ/UMA spans drop from 686,940 to 224,555 ns and
      from 963,550 to 503,550 ns.
    - The paper machine refuses it (CAPACITY_NOT_ADMITTED) on three services:
      - parallel gates 10,662,008 against 10,365,264;
      - decoders 14,505 against 14,238;
      - classical bandwidth 21,119,280 against 20,730,528 bits/us.
      The heavier AutoCCZ factory contract (120,120 gates and 165 decoders per factory) pushes a
      schedule that R2 does not fit to capacities.
    - So R2 needs capacity-aware scheduling (queueing against machine services) before the faster
      AutoCCZ program can be admitted on the paper machine; formalrv-11's staged compiler has it.
- 2026-09-29, the IQFT's exponent-bit loop is summed by region, not trip by trip. Engine steps
  IQ1–IQ3 (`compiler/_scratch/vm_iqft/stage_iq*.py`) and SE (`compiler/_scratch/vm_stepevery/stage_se.py`)
  are installed in `ftq_vm/ocaml/resource_vm.ml`; the pre-install source is in
  `compiler/_scratch/vm_final/canonical_backup`.
  - IQ1: a region of a loop with numeric bounds is bounded by its own box, not the whole loop's
    range. Before, region p ∈ [4, 7) got the reading gadget's span for p = 63. At small IQFT
    scales this made the VM refuse valid listings (QUBIT_BUSY); at the paper point it forced the
    trip-by-trip fallback.
  - IQ2: a one-trip loop passes a split request or refusal outward at once. Walking it trip by
    trip would repeat the same walk. This is the safe part of the reverted X8.
  - IQ3: step X7 binds a one-trip region's index to its number only where the trip exists
    (numeric bounds, or a trip count of at least 1 over the region). Otherwise the index stays
    symbolic, so the triangular bound u ≤ m − 1 survives.
  - SE: a declared `step S` whose S does not mention its own index is walked as `every S`, which
    is exactly the same loop. It fixes the NONUNIFORM_LOOP refusal ("symbolic operator ^") on
    grid-layered, table-guarded CZ grids. SE never fires where `every` would be re-summed as
    `step`.
  - Result: the IQFT-only listing (`clock/ge_a2/iqft/loose.sysprog`) is RESOURCE_VALIDATED with
    the same runtime (12,892,442,345,535 ns), peak (65,058,173) and services as before. It takes
    30 cpu s instead of 1,399 s and 487,898 summary nodes instead of 30.0 M, with no trip-by-trip
    walk.
  - Instruction, call and location counts are looser upper bounds for the IQFT (+26.6%;
    `qubit_ns_all` +4.35%): a region charges every trip at its largest inner trip count. Making
    them exact needs counts kept as expressions through summaries (engine stage 4).
  - Checks:
    - v44 suites: 0 mismatches. `test_step` has the same 42 pre-existing mismatches as before,
      and `test_step_split` the same 48 trip-by-trip cases.
    - `ftq_vm` `test_ocaml_*`: 49/49.
    - `test_iq_regions.py`: 280 cases, 0 mismatches; the old build fails 78 of 80.
    - 645-program corpus: every report key unchanged except cpu (IQ stages).
- 2026-09-28: the compiler side is APPLIED to main (working tree, not committed; record and
  rollback in `compiler/_scratch/clock/APPLY.md`). Selection: `--opt synth-rotations` and
  `FORMALRV_DECLARED_STEPS=1`, both off by default; flag-off listings byte-identical (25 checked).
  The VM side (steps A-N) lives in the scratch engine VM `compiler/_scratch/vm_bigint/v44`
  (frozen `resource_vm_v44o.exe`); the canonical ftq_vm VM does not read `table`/`step`/`case`/`Σ`.
