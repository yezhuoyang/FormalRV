# Proto VM refinements for GE2021 (formalrv-71 task, 2026-10-04)

User decision cited for every change below: "2026-10-04, user (formalrv-71 session): every GE2021
result must pass the independent resource VM; VM changes only as general, sound refinements;
syndrome rounds inside a patch are unrouted, only gates between patches are routed".

Base: a scratch copy of `resource_vm.ml`, the VM as merged on 2026-10-04.
Working sources: `vm/`. Diff: `PATCH.diff`. Nothing in the source names GE2021, a gadget or a
listing. The owner's binding constraints (`OWNER_NOTES_0e.md`) are kept:
- busy windows: the staircase (F1) is built from the region's busy window and is clipped to it;
  every summary still carries `busy`;
- the phases patch: F3 reads routing in the base contract and in every `maintenance.<phase>`,
  `maintenance@<Code>` and `maintenance@<Code>.<phase>` contract;
- failure memoization: nothing new reuses a memoized failure; F6's caches drop successes only.

Binaries of each step are in `bin/` (`vm_f1.exe` .. `vm_f6f.exe`; `vm_f6f.exe` is the final
build of `vm/` apart from diagnostics, with the source of each as
`bin/resource_vm_<step>.ml`). Test scripts are in `tests/`; results in `runs/`.

Terms: "sound" = the VM never admits a listing whose real execution overruns a capacity, breaks a
dependence or runs past a declared span. "Monotone" = every figure is the same or lower than the
base's, and no refusal is added, except where noted (F3 is a fix and adds refusals on purpose).

---

## F1. Staircase service charge for the regions of a split `every` loop

**Where.** New top-level `staircase` (before the template code); `absorb ?ramp` in `walk_frame`;
the `every`-loop region passes `~ramp:(period, count, service_overlap, busy_c, child.services)`.

**Rule.** A region of `n` trips, period `p > 0`, per-trip busy window `[c0, c1)` relative to the
trip's start (the body summary's busy window; region start `at` already includes `child.start`),
per-trip services `U = child.services`, and `o = service_overlap` (the existing bound on trips
reserving at once). The base charges `o*U` over the clipped window `[w0, w1)` (the region summary's
busy window clipped to its horizon). The staircase charges, inside the same window,
- `+U` at `u_j = clip(c0 + j*p)` for `j = 0..o-1`,
- `-U` at `d_k = clip(min(w1, c1 + (n-o+k)*p))` for `k = 0..o-1`.

It falls back to the flat pair unless `p > 0`, `1 < o <= n`, `s.services = o*U` exactly and
`u_k < d_k` for every `k` (so the curve never goes negative and the sweep's negative-demand check
cannot fire). Above `FORMALRV_VM_STAIRCASE_GROUPS` steps (default 4096) consecutive steps are
grouped: one up-step at the group's earliest up, one down-step at its latest down.

**Soundness** (the lemma corrected as in `seq_calls.check.md` I1). The base already assumes every
trip `j` reserves only inside `[at + j*p + c0, at + j*p + c1)` and only `U` per service, and that at
most `o` trips reserve at once; nothing else is assumed here. Let `A(t)` be the trips whose window
has opened by `t` (only those reserve) and `D(t)` the down-steps fired by `t`. Live trips
`<= min(A(t), o)`, the number of fired up-steps. If down-step `k` has fired, every trip
`j <= n-o+k` has closed its window (by `c1 + j*p <= d_k` unclipped, by `w1` in any case), so live
`<= o - D(t)` when `D(t) >= 1`; with `A(t) <= n` and `o <= n` this gives live `<= min(A,o) - D`,
the staircase value. Per service the demand is at most `live*U`. Every step interval
`[u_k, d_k)` lies in `[w0, w1)`, so the staircase is pointwise at or below the flat charge:
it cannot add a refusal. Grouping only moves up-steps earlier and down-steps later. Only service
events change: times, horizons, bases, ports, ownership, records, memory are untouched.

**Grouping cap.** 4096 groups. GE2021's phase-up loop needs `o = 64` steps, the lookup leaf
`o = 168`: no grouping happens there. With 16 groups the phase-up loop would still be refused
(2,972,280 > 2,834,944, `seq_calls.md` §3), so the cap is kept large.

**Tests.**
- `tests/run_targeted.sh` F1 block: `repro_split` 320 -> 200 (validated, = unsplit), `mini/split_quot`
  600 -> 300, `oc_check/shifted_*` (regions with different offsets, the counterexample to the seam
  envelope): charged exactly the real 580, refused at limits 400 and 560, admitted at 590
  (the base refused at 590 with 600: an imprecision, the real demand is 580 <= 590); controls
  `rec_seq`, `rec_overlap`, `sym_seq`, `const_overlap`, `sym_overlap_*` unchanged.
- `tests/fuzz_services.py`: random program-level listings with one or two nested `every` loops whose
  timestamps and operands use `/`, `%` and truncated subtraction of the indices (forcing splits),
  routes and gates. The strict Python interpreter (`ftq_vm.sysprog.execute`) gives the exact
  service peaks. Checked per service: oracle <= proto <= base; equal times, peaks, instruction
  counts. Seeds 1, 2, 5, 9, 11, 77 (1,650 listings, on F1 and on the later builds): 0 violations, about 20 % strictly tighter. With
  `FORMALRV_VM_STAIRCASE_GROUPS=1` (all one group, = flat) 0 tighter, and with 3: 0 violations.

## F2. Two-symbol truncated subtraction in `seval` raises `Split_loop` (patch A1 only)

**Where.** New `monus_partition` before `seval`; `seval`, `'-'`, after `monus_piecewise` returns
`None`.

**Rule.** A sign-changing difference affine in loop indices (integer coefficients, no parameter;
only `loop#N` symbols, not residue classes, `sum#` binders or abstracted arguments) raises the same
partition request that the affine evaluator `eval` raises: one index, the exact pivot; several,
halve the index with the smallest remaining range. A2 (the case-selector retry) is NOT applied.

**Soundness** (`nonuniform.check.md`, confirmed 3): only a partition request is added. Its
consumers re-walk the sub-ranges with every check and place them at exact offsets, or refuse
("loop partition could not be localized", `PARTITION_LIMIT`). Nothing is merged, widened or sampled.

**Tests.** `run_targeted.sh` F2 block (the design's `repro/` and `check/` listings): `grid_monus`
validated at 102,400 ns; all negative controls refused at the right check (`neg_span_tight`,
`neg_late_corner`, `span_earlier_neg` CALL_SPAN; `neg_cross_trip`, `neg_boundary_busy`,
`neg_callee_busy` LOOP_BORROW_OVERLAP; `neg_*_oob` REGISTER_BOUNDS; `par_limit2`
CAPACITY_NOT_ADMITTED; `after_neg` QUBIT_BUSY; `store_*` CASE_RETURNS_STORAGE); `grid_arm_offrange`
stays refused (REGISTER_BOUNDS) and `store_pos` stays CASE_RETURNS_STORAGE, as A1 without A2 must.

## F3. Maintenance routing is charged; unread contract fields are refused (a FIX)

**Where.** `maintenance_contracts` (base contract and phases), and a field check at the start of
`interpret`.

**Rule.**
1. A declared `qubit_routing_bandwidth` of `spec maintenance`, `maintenance.<phase>`,
   `maintenance@<Code>` or `maintenance@<Code>.<phase>` is a per-block load (`mc_load.(4)`), added
   like the other loads (phases add to the base). It is charged for the data blocks at the root and
   for every live patch allocation (`block_load`). Absent, the contract declares no routing load.
2. A maintenance contract may declare only fields the VM reads for some maintenance contract
   (block_qubits, measure_qubits, gates, decoders, classical_data_bandwidth, ancilla_bandwidth,
   qubit_routing_bandwidth, round, buffer_bits, decoder_window_rounds, period, syndrome_bits, blocks,
   logical_ancilla); a factory contract only output_qubits, workspace_qubits, latency, gates,
   decoders, classical_data_bandwidth, qubit_routing_bandwidth. Any other field (qubits, factories,
   latency, classical_memory, ... on a maintenance contract; ancilla_bandwidth, factories, ... on a
   factory contract) is refused with `SPEC_FIELD` instead of being ignored. Fields read for some
   contracts but forbidden on others keep their existing refusals.

**Why a fix.** The base read gates, decoders, classical and ancilla only (`d.(0)`, `d.(2)`,
`d.(3)`, `d.(5)`); a declared routing load (`oc_check/maint_route.sysprog`: 250 x capacity) was
validated. Now it is refused.

**Not covered (recorded, not changed):** `qubits_min`, `runtime_min` and `pending_syndrome_bits`
are read by no code path for any spec; they are lower bounds or information, so ignoring them
cannot admit an overrun. GE2021's program spec declares `qubits_min`/`runtime_min`; refusing them
would refuse GE2021 for a reason unrelated to capacity. Gadget specs read qubits, runtime,
returned_ancilla_qubits and the six services.

**GE2021.** Its `spec maintenance` declares no routing, so nothing changes for it. Under the user
decision quoted above (syndrome rounds inside a patch are unrouted) that is the intended contract.

**Tests.** `tests/test_f3.py` (15/15): routing refused/admitted at the exact hand-computed totals
for the base contract (2 x 300 + 20 = 620 > 400; 2 x 100 + 20 = 220), a live patch (150 + 150 + 20
= 320 at 320 and refused at 319), a phase (2 x (100 + 50) + 20 = 320), per-code contracts
(70 + 30 + 40 + 20 = 160), an absent field (20, as before); `SPEC_FIELD` for qubits, factories,
a phase's latency, a per-code classical_memory, a factory's ancilla_bandwidth; the existing
`period` refusal unchanged. The base VM validated every one of the refused cases.
`tests/cmp_memtests.sh`: the 30 mem_vm maintenance/classical-memory listings x 3 modes, identical.

## F4. Sums without a closed form: exact term-by-term values

**Where.** `seval`, `Sum` (with `sum_memo`, `expr_free`, `sum_memo_key`); the step-loop horizon
(`Symsum.sum symbol lo_p hi_p s_p`).

**Rule.**
1. `Σ v < n . body` whose closed form fails (`NONUNIFORM_LOOP`, e.g. a table read at a table-valued
   index) is evaluated as `Σ_{i<n} body[v := i]` when `n` is a numeric integer at the point. Each
   term by the affine evaluator when every free variable is a number (exact on numbers: the same
   monus, floor division, powers and table entries), otherwise by `seval` (each term must have a
   value, else the original refusal stands). Small all-numeric sums (<= 64 terms) are evaluated term
   by term directly. Results of the fallback are cached by (expression, values of the free
   variables) when all free variables are numbers. A global budget (`FORMALRV_VM_SUM_TERMS`, default
   4 x 10^8 terms) keeps the original refusal past it.
2. A step loop's horizon whose closed form fails is the exact sum of its trips' steps when the
   region bounds are numeric and the step mentions no other symbol, used only for a region of a
   split loop or a loop of more than 4096 trips (otherwise the existing exact per-trip walk is kept,
   which is at least as precise).

**Soundness.** Both are the definition of the sum, computed exactly with big integers; nothing is
bounded, sampled or widened. A value that cannot be computed keeps the original refusal.

**Tests.** `tests/f4/`: a gadget whose span and a step loop's step are
`Σ i < n . Step[Start[i] + 1]` (300 ns at the test tables): validated with runtime 325 = 300 + 25;
span one short -> CALL_SPAN 300 > 299; an operation 70 ns before the end on the loop's qubit ->
QUBIT_BUSY; a bounded table -> refused as before. The IQFT extract's span sum (2.57 x 10^6 terms)
evaluates (runs/small/f4_iqft.*).

## F5. A call's span bounded by its maximum over the region's points (budget check)

**Where.** The call's `duration` (`q_ceil hi` of the span's interval) in the call code; new
`domain_max`.

**Rule.** Only when the interval's upper end exceeds the callee's `runtime` contract: the span's
largest value over the region's index points (the enumeration `domain_nonnegative` already uses,
at most 10^6 points) replaces it, if smaller.

**Soundness.** The maximum over a superset of the region's points is an upper bound of the span at
every point, so every use of `duration` (budget, layout, the next base `time + dur_hi`, clipping of
windows) stays an upper bound. CALL_SPAN is still checked point by point as before.

**Tests.** `tests/f5/budget_*`: a callee with span `Σ k < Len[e] . Step[k + Start[e]]` and runtime
contract 130 called for e = 0..3 (spans 30, 90, 30, 130): the base refuses with the interval 280;
proto validates (runtime 280 = the sum of the four spans); contract 129 -> GADGET_BUDGET 130 > 129.
`x_iqr40` (the p = 40 IQFT read extract, `design/`): validated with exactly the figures of the
hand-unrolled `r_iqr40u` (5,480,068,585 ns, 14,025,453 qubits, same six services).

## F5b / F6. Ownership refusals of symbolic step-loop regions, and the IQFT walk scale

After F4 the full listing stopped at `SSA_REALLOCATION` (L:24340, the second `synthRotnZ` call in
`gIdealIQFTRead`'s `u` loop). Trace (`V44_TRACE=3`, new diagnostic): in a 2-trip region of `u` the
call's ancilla site is `221164342*u + rv_anc + 113739444` with count 113,739,444 (the callee's
`348894*Len[e]` at its maximum over the region), against the first call's retired hull
`334554892*u + rv_anc + [0, 113739444)`. At u = 1 the real first call uses 348,894 qubits and the
second starts right after it: the identities are disjoint. This is an imprecision (a table-valued
count taken at its maximum over a symbolic region), not a violation: a single-trip walk admits it,
and the negative control below shows a real reuse is still refused.

**F5b rule.** The existing fallback "regions of a split step loop that refuse with an ownership or
record code are walked trip by trip" (per_trip) now also applies to an unsplit loop of more than
one trip.

**F6 rules.**
1. Inside a step-loop region of more than one trip with numeric bounds, an ownership refusal
   (`SSA_REALLOCATION`, `DOUBLE_ALLOCATION`, `USE_AFTER_RELEASE`, `SYMBOLIC_OWNERSHIP`) halves the
   region, exactly like a partition request (region budget 256); single trips are walked with the
   index's number. Past the budget the refusal reaches the F5b per-trip fallback.
2. A parametric walk that refuses because a table is read over a parameter's whole range
   ("symbolic bound: table ...") is retried with the formals that the gadget reads as table
   indices kept concrete (the existing `Retry_param` / `param_excluded` mechanism used for
   non-affine parameters). The parametric summary is then one per index value and is reused.
3. The summary caches (`summaries`, `param_summaries`) keep two generations of at most
   `FORMALRV_VM_CACHE_LIMIT` entries (default 4,000); an entry found in the old generation moves
   back. `cached_gadget_instances` reports insertions (equal to the table size when nothing is
   dropped). Since 8 November 2026 an entry that leaves RAM is spilled to disk and read back, never
   walked again (docs/design/VM_NEUTRAL_CACHE.md). (A first default of 60,000 let the full listing grow to 7.2 GB by the 1,003rd of
   3,029 IQFT steps; 3,000-4,000 costs no time on the n = 200 extract: 404 s against 360-406 s.)
4. A `Σ` binder's relational range is removed from the global `relational` table when its
   evaluation ends (the closed form does not mention the fresh `sum#` symbol, which is never used
   again). It leaked about 15,000 entries per IQFT step (630,649 entries at n = 40).

**Soundness.**
- Rules F5b and F6.1 add no admission rule: each region (or trip) is walked again with every check
  and placed at exactly the sum of the steps before it (the step loop's existing split path); a
  refusal that is real at a trip is raised again by the single-trip walk (it has no loop symbol
  left to halve) and then by the per-trip walk. Sub-boxes only shrink intervals.
- F6.2 only changes which formals are parameters; the parametric walk is itself the proof, and an
  instantiation that fails its obligations falls back to the exact walk, as before.
- F6.3 drops only successful memo entries; a dropped entry is walked again. No failure is memoized
  by it (the owner's profile-failure memo is untouched).

**Tests.**
- `tests/iqft/x_iqft_n3.sysprog` (the IQFT extract with nE = 3): base refuses (Σ), F4 refuses
  SSA_REALLOCATION, F5b/F6 validate. `x_iqft_n3_realreuse.sysprog` (the second call's base moved
  onto the first call's identities: a real reuse): refused SSA_REALLOCATION at L:24340 by F6.
- `x_iqft_n40` / `n200`: identical verdict and figures under F5b, F6 (all variants) and with a
  cache limit of 20,000 (evictions) as without.
- `tests/f5/ssa_*`: a 2-trip loop with a table-valued callee count: validated (2,400 ns at n = 2);
  a real overlap (base shifted by one) refused SSA_REALLOCATION.

## Regression (all steps)

- `tests/regress_proto.py`: the 591-program corpus of `mem_vm/regress.py` (ftq_vm/listings,
  ftq_vm/fixtures, compiler/examples, compiler/test, FormalRV/Examples, <= 3 MB), three modes
  (default, `--bounds-only`, `--validate-resources` with actual services), base vs each step:
  591/591 byte-identical in every mode for F1, F2, F3, F4, F5, F6, F6d, F6e and the final F6f
  (`runs/regress_*.log`).
  So no corpus listing reaches any new rule; the new behaviour is exercised by the targeted tests,
  the fuzz and the GE2021 runs.
- The OCaml VM's test suite (the 13 ftq_vm unittest modules that drive the native evaluator,
  `tests/run_ocaml_tests.py`, which substitutes the executable without building in the tree):
  base 90 ok, 1 fail, 1 error; F3, F6, F6d, F6e and F6f identical, test by test
  (`runs/tests/*.json`). The fail and the error are
  environment issues of the harness (a launcher test running `python3 -m ftq_vm` outside the repo
  root, and a compiler test reading a missing `examples/multicode/measurement.qppm`), the same for
  the base.
- No test files exist in the merged folder (`vm-merged-20261004` has only `ph.patch`, `rr.patch`).

## Diagnostics added (no effect on verdicts)

`V44_TRACE=3` prints the site and the retired groups of an `SSA_REALLOCATION`; `V44_TRACE=5`
prints each parametric walk's eligible and chosen formals. Diag counters: `staircase line N`,
`span-pointwise line N`, `step-sum-terms line N`, `step-halve-ownership line N CODE`,
`param-exclude-table NAME FORMALS`, `step-regions-refused ... (unsplit)`.
