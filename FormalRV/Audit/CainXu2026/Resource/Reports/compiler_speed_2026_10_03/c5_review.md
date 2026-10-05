# C5 proposals: adversarial review (read-only, 2026-10-03)

Nothing was run or edited. Log actually on disk:
FormalRV/Audit/CainXu2026/Resource/System/Full/staged_compile_f_stopped_in_listing_checks.stderr.log
(the name staged_compile_f.stderr.log no longer exists).

## What the log confirms
- C5 total 6,946.94 s (line 270), heap 3,742 -> 6,545 MB. Run e: 5,909.95 s. No per-unit line.
- 239 `[c5]` items. 183 are unaryQROMSegCoh "ending at" items.

## Where the analyst's numbers are wrong
1. Extent sizes are half what was stated. Counting ` | ` separators in the trip items:
   powerProduct 206 ends x 206 starts (not 411), powerProductRelease 58 (not 115),
   cxIQFTRead 28 (not 55). So n is about 200 in powerProduct's block: 21k pairs, 42k trip calls.
2. Presences in the 183 frame items (occurrences of `(1 - (1 - `): 59 have none, 28 have one,
   30 two, 30 three, 3 four, 30 five, 2 six, 1 eight. 66 have three or more, not 133.
3. The cost model for a failing goal ignores the short-circuit in sysc_prove.ml:389
   (`prove c1 goal && prove c2 goal`). A goal that fails in its first case stops there. The 183
   frame goals need the product fact 2^d*W >= W in every case, so the leftmost path fails after
   at most 8 nested splits: about 9 nodes, not 511. Estimate drops from 10-100 s to roughly
   0.2-2 s per failing `le`, i.e. minutes in total, not the 6,947 s.
   The exponential cost is paid by goals that SUCCEED through splitting (every leaf must be
   proved) and by goals that fail late (e.g. a pair that holds except where presences are 0).
   The profile cannot tell these apart; P0 must count splits per le, by outcome.

## Order/global-state hazards the analyst did not list
- Sysc_lin.atom_expr keeps the first expression per atom key and is kept across the run on
  purpose (sysc.ml:395-397 comment: "Sysc_lin's atom table is not a cache: it is kept").
  Sysc_lin.normalize rebuilds expressions from it (sysc_lin.ml:643). Any change in which
  Sysc_lin.poly calls C5 makes, or in their order, can change the representative expression and
  so later emitted text. Affects P5, P6 (as written), P8.
- Sysc_lin.node_ids (sysc_lin.ml:588-592): opaque atoms are named `#<count so far>`. Skipping or
  adding poly calls shifts the numbers; Mono orders monomials by these strings. Affects P6
  (keys of every presence computed eagerly), P8 (a cache hit skips a unit's calls).
- Sysc_prove tables (atom_expr, monus_atoms, div_atoms, pow_atoms, sum_classes) are never reset
  anywhere (grep for reset/clear). Good for P2; P4 and P8 skip registrations in them.
- Farkas limit `max 400 (4*(n+m))` (sysc_lin.ml:133) depends on the row count m: P7(d) must keep
  the limit computed from the original m.

## Verdicts
P0 sound, do first; add splits per le and by outcome, time in attempt 3, time in join.
P1 sound (necessary condition, exact simplex); gain unmeasured.
P2 sound with strong off; the most likely real gain. Also share the poly memo by context id.
P3 sound; small (27 + 4 pair items without a power of two).
P4 sound only if the prover is sound; helps reverse directions of 45 pairs only. Small.
P5 verdict-equal; gain small by the analyst's own estimate; poly call order changes.
P6 result list equal; must keep presence keys lazy and apply at line 947 only.
P7 (a)-(c) sound; (d) needs the original limit.
P8 not shown byte-identical (global tables); no hit after a compiler rebuild, which is the
   current workflow. Use SYSC_C5=off / SYSC_C5_UNITS instead for iteration.
P9 may be slower (a failing bounded goal is paid by goals attempt 1 proves today).
P10 changes the report: not allowed under the rule.

## Missed
- sysc_keep.ml:896-897: `at next s`, `at next ps` are rebuilt for every (end, start) pair;
  each is a fresh node, so fold, Sysc_lin.poly and the context memo all miss. Hoist out of the
  loops (206 instead of 42,436 substitutions in powerProduct). Same goals, same order.
- sysc_keep.ml:814-830: attempt 3 builds a context with an empty memo on every call (and from
  `!src` with a fresh c0 when a variable is shifted), so both polynomials are rebuilt with their
  LPs on every `le` that attempt 1 did not prove. Cache the context per (scope, shift set,
  fact set).
- C5 is report-only and reads only P5's output. Iteration runs can use SYSC_C5=off today
  (saves 6,947 s, no code change); a final compile runs it. Units are checked independently, so
  SYSC_C5_UNITS partitions can run as separate processes once memory allows.
- Heap +2.8 GB in C5: the compile-wide physical fold memo (sysc.ml:164, gexpr.ml:361-376) and
  Sysc_lin.poly_memo (1 M entries before reset) retain every expression C5 builds.
