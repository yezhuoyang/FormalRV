# Fast P6 for the staged .qec -> .sysprog compiler (2026-10-08)

`patch.diff` is against `caad2311` (`compiler/lib/qec_to_sys/{sysc_lin,sysc_opt,sysc_schedule}.ml`).
It applies cleanly to `6459cc26` (the copy in `rebased/`, which has ea234d39 keep-routes).
The full fan8 run uses that copy.

## What was quadratic, and what replaces it

### 1. `pipeline` all_free (powerProduct: 3,672 s and 5,036 s on the cut, 5,511 s in fan8)
The old code compared every item pair (n x n) by `conflict`, which compares every access of
one item with every access of the other. In powerProduct's inner loop (`qecSpecial51`,
n = 109), a `magic |CCZ>` op has 18,099 work-qubit accesses. That gave three costs:

* **Substitution.** For the shifted trip, `Sysc_opt.subst_prog` substituted each work-qubit
  index on its own. Each one re-copied the shared base `445914*((2^(k-1)-1)*(q50-1)) + ...`,
  so the physical fold and form caches missed 18,099 times (638 s for this one item).
  Fix: one `IndexNodes` memo per `subst_prog` call and per shifted call/loop footprint. Shared
  nodes are substituted once. The result is the same syntax, now shared.
* **Pair enumeration.** Replaced by `conflict_matrix`, which handles all pairs at once.
  Accesses are grouped by space. Same-signature literal intervals go through a sweep (each
  interval start meets the intervals open on the other side). Symbolic lengths are handled
  by class bitsets. Negative lengths (never seen) are compared pair by pair. The prover runs
  once per distinct cross-signature span pair, and only while some item pair it would decide
  is still open. Write/read and family-member rules are the same as in `conflict`.
* **Prover calls.** The trip at `w + 1 + rv_pipedist` has signature `S + 445914*rv_pipedist`,
  so all 18,176 x 18,176 base/shifted span pairs are cross-signature. A new function,
  `Sysc_lin.rising sa sb`, holds when `sb - sa` has only positive coefficients, reads no
  quotient and the product rules are off. In that case `provable_ge (sb - sa + c)` stays true
  as c grows; the argument is written above `rising`, case by case over `nonneg` and the two
  steps of `two_facts`. So the least proved constant, found by bisection (about 20 calls),
  separates every pair at or above it, and only the pairs below it reach `may_overlap`.
  Those pairs get exactly the old `separated` call.

Smaller exact speedups in `Sysc_lin`:
* `merge` uses a sort and one pass instead of a Hashtbl. The output is the same: 1M random
  cases agreed.
* `sig_terms` is memoised (it is a pure function of the string).
* `two_facts` builds its candidates lazily, in the same order.
* `geq_by` has a memo keyed by (facts_gen, extra, sa, sb, cb - ca).

### 2. Late placement (yoked round: 2,523 s scan + 505 s live updates, 262,071 items)
* **The scan.** For each movable i, the old loop looked at every later j to find the least
  start of a conflicting j. `Late_index` holds the items already passed, at their final
  starts. It has a cell table for short same-signature intervals, a list for long ones,
  per-signature minima for symbolic and negative lengths, and for other signatures the
  distinct spans in start order, with the prover asked until the first span that is not
  proved apart. Each case follows `may_overlap` case by case. Reads meet only writes.
* **The live profile.** A move did `add_range t inf (-dl)` and then `add_range t' inf dl`,
  touching every later breakpoint. It is now `add_range t t' (-dl)`, which gives the same map:
  the same keys at t and t', and the same values. `live_events`' "shift the first match" is
  now an index from (time, delta) to positions; the list is rebuilt in its order.
  `max_level_in` stops at b (it already ignored keys >= b).

## Why it is sound and byte-identical
Every shortcut returns `conflict`'s answer, so no pair is pruned unless the prover would
also reject it:
* The sweep and the class sets are exactly `may_overlap`'s same-signature, zero, symbolic
  and negative cases.
* The threshold rests on the monotonicity proved under `rising`.
* The memos are keyed by everything their functions read: facts_gen covers the facts and the
  product-rule switch.

During development, a check mode (removed from the patch) recomputed the old `conflict` for
every pair and the old scan for every movable item, and failed on any difference.

## Tests and results (see report)
* Corpus (FormalRV/Examples, 66 cases): byte-identical between the caad2311 binary and the
  new one, with the check mode on (CHECK=1), in three configurations: default options; the
  fan8 options without maintenance; and the fan8 options with background maintenance.
  `corpus_diff.py` is the script.
* powerProduct cut (`cuts/pp.qec`, one call powerProduct(6, ...), `--maintenance none`):
  base 2 h 30 min, P6 powerProduct 3,672 s + 5,036 s. New: 321 s total, P6 powerProduct
  10.7 s + 17.0 s. Listing md5 11d15dfd... in both.
* Yoked cut (`cuts/yk.qec`, the program's first trip; `SYSC_P6_ONLY=surfaceRound__YokedSurface2D_d11_w16`,
  without reserve-maintenance): segment placement 2,790.6 s (late scan 2,523 s, live 505 s)
  -> 19.2 s. Scheduled body md5 018a7543... in both.

## P3 maintenance contract (extra item)
P3 does reuse P6's result for a round helper that P6 scheduled (`maintenance_helper` looks in
`scheduled` first). It recompiles only the phase helpers `__inner` and `__outer`. The program
never calls those, so P6 never schedules them. `reserve-maintenance` compiles them too, but
before `background_reserve` and `patch_maintenance` are set and on a fresh context (its own
fresh-name counter). P3 compiles them on the main context under the reserved capacity, so its
schedule and names can differ, and reusing the earlier result would not be byte-identical.
After fix 2, each compile of the yoked phase helper costs seconds (it was 2,600-6,700 s), so
P3 is no longer a hotspot.

## Full fan8 compile (rebased on 6459cc26 + keep-routes=surfaceRound__Surface)
`full/run.sh`, memory guard `full/guard.sh`; log `full/err.txt`.
* Total time: 6,018 s (1 h 40 min). fan8 took 54,907 s (15.2 h).
* P6 schedule: 368.9 s (fan8: 7,207.7 s + 11,836.9 s). powerProduct: 12.0 s (fan8: 5,559.8 s).
  yoked round: 21.9 s (fan8: 5,626.0 s).
* P3 maintenance contract: 1,336.8 s (fan8: 8,207.7 s). The yoked `__inner` placement now
  takes 9 s. What remains is C2/C4 on the phase helpers.
* Phases now: L1/L2 listing 1,495 s (L2 demand 1,441 s: gLoop1 948, tailAfterPrimes 491),
  P3 1,337 s, reserve-maintenance about 1,050 s (unlabelled: C2/C4 of the yoked phase
  helpers), C4 syscalls 616 s, L2b 520 s (powerProductRelease 414 s), C2 382 s, P6 369 s,
  P1 160 s.
* Listing: md5 ba0cee8b..., not c10687d4. The two files have the same line count (335,093).
  After renaming the fresh binders rv_step28 -> rv_step1, rv_trip30 -> rv_trip3,
  rv_trip46 -> rv_trip19 and rv_trip54 -> rv_trip27 (all offset by 27), every line is equal
  except two, which hold the same summands in a different order: the sum is sorted by printed
  text, and the names changed. `fresh_sum`'s counter is global. In fan8 the discarded first
  compile used 27 sums; with keep-routes that compile does not happen. This patch does not
  touch the counter or its callers. The powerProduct cut, which still compiles twice, is
  byte-identical.

## Tests
* `dune build @test/runtest-{staged_surgery_window,stream_z,multicode_sys,code_phases,phased_maintenance,synth_multicode,prefetch_magic,order_facts}`: exit 0.
* `dune test` (rebased copy, with `compiler/examples`): one failure, `fuse_fanout_chain`
  ("one family: the chain prints R1's bytes"). It fails the same way on unpatched 6459cc26
  (`headorig/`, now deleted).

## Long compiles: checkpoints and live progress (2026-10-24)

Pinnacle's System compile runs for about a day, most of it in P6 on a few units (pnReverseStep
3.0 h, pnAccumulate 2.5 h, pnPrimeStep 3.9 h, the entry contract more than 7 h). One run was ended
by a time cap 7 hours into the entry contract and everything was scheduled again.

- `SYSC_P6_CACHE=dir`: after P6 schedules a unit, before K6 (so a K6 refusal keeps the schedule),
  its `Sysc_schedule.unit_checkpoint` is written to `dir`: the scheduled body and span, the unit's
  entries in the per-unit tables (spans, formals, live and printed peaks, footprints, windows,
  contract services and the rest), the two name counters and the trip conditions, and beside it
  the listing tables scheduling it registered (`.tables`; a `.p6` without them derives its step
  tables again, QEC_TO_SYS_PASSES.md F85). A unit K5
  accepted leaves a marker. A later compile with the same key restores the unit (and puts back the
  context `unit_` leaves for the checks after it: the unit's quantified clauses, frame facts and
  contract) instead of scheduling it again; K6 checks every restored unit again. A compile killed
  in P6 then loses only the unit it was in.
- The key is the compiler binary, the digests of the .qec, machine, point and budgets texts
  (`Sysc.checkpoint_inputs`, set by `qec_sys_staged`), the `SYSC_` settings that change a compile
  (not the profiling, dump, report-only and C5 switches), the pass's options and the unit.
  `SYSC_P6_CACHE_KEY=tag` stands in for the binary: for a change outside P1-P6 (a checker), under
  the user's responsibility.
- Checked: the staged corpus compiles byte-identical to the base build with the cache off, filling
  it (212 P6 checkpoints, 212 K5 markers), restoring every unit from it, and with half the
  checkpoints removed (restore and schedule mixed); the same verdicts each time.
  With `.tables` (2026-10-25): byte-identical again with the cache off, filling it, restoring
  every unit, and with every `.tables` removed.
- `SYSC_P6_CACHE_FORCE_KEY=key` restores another key's checkpoints (a machine whose capacities
  only grow: the schedules fit it, and K6 checks every restored unit against the allocated program
  again), `SYSC_P6_CACHE_BINARY=path` keys by another binary.
- `SYSC_PROFILE_LIVE=N` (with `SYSC_PROFILE=1`): every N seconds the current unit's P6 times so far
  and the categories open at that moment.

The prover changes behind P6's speed on Pinnacle (each byte-identical on the staged corpus):
fact generations per context (b50c23aa, cb69534f), answers per context (11be4ebe), no fact added
twice (f2f673a2), the cancellation test before two facts (176c0107), two facts over a context's
parent (5d4c5247), and the opt-in `reuse-instances` (9d0536d7, QEC_TO_SYS_PASSES.md F84).

