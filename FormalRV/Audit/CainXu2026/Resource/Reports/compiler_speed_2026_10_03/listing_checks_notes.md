# listing_checks: K6/C6 re-run, C6 spans, L1, L2, L3, P7 render

Read-only study, 2026-10-03 08:40-09:00. Nothing was run except two streaming Python scans of
`scratchpad/diag/initg.sysprog` (scripts beside this file: `listing_checks_stats.py`,
`listing_checks_times.py`). Line numbers are as read; the owner was editing `sysc.ml` and
`sysc_keep.ml` during the study (per-unit `K6+C6` and `C6 spans` timers appeared at
sysc.ml:79-84 and sysc_keep.ml:1337-1342), so later lines may be off by 4-5.

## What the logs prove

| Run | Wall | Sum of top-level stage timers | Remainder = listing_report | What ran in it |
|---|---|---|---|---|
| C | 17,872 s | 17,142 s | 730 s | old spans + L1 + L2 (refused at L2). No K6 re-run (no dump) |
| E | 18,935 s | 16,336 s | 2,599 s | C6 spans to the end (1,217 open), refused before L1 |
| F | 29,581 s at stop | 17,937 s | 11,644 s, unfinished | K6+C6 re-run (dump on, so `lasc` kept), then spans ... |
| initg | - | - | 950 s (timer) | spans + L1 + L2 + L3, no K6 re-run |

- The only new work in F relative to C and E is the K6+C6 dependence re-run (sysc.ml:377 keeps
  the allocated units when `SYSC_DUMP_LISTING` is set; sysc.ml:72-84 then re-runs `Sysc_keep.k6`
  on every unit) and a newer prover.
- P6 per-unit timers leave most of the unit time unexplained by the scheduler's own sub-timers:
  logicalFrameZ_ 178 s with 3.6 s accounted, logicalFrameY_ 295 s with 6.7 s, logicalLadderY
  767 s with 56 s, unaryQROMSegCoh 7,908 s with 759 s. The P6 hook wraps the scheduler and K6
  together (sysc.ml:391-405). Whether the remainder is K6 or untimed scheduler code is not
  proved by the log. If it is K6, the re-run in listing_report repeats about 9,700 s.
- P7 render: 315 s for 190.7 MB / 2.29 M lines (initg).

Listing sizes in initg (measured): surfaceRound 55,420 lines (3,822 routes of 11 qubits, 38,220
CNOT); encodeYPlus 454,042 lines (652 routes, largest 1,781 qubits, 451,488 CNOT);
logicalLadderX 657,530 lines (1,480 arms, one route per arm, largest 1,487 qubits);
logicalLadderZ 1,054,444 lines; frame helpers 2,962 lines each with lines up to 22 KB;
qclaInitG 8,759 lines, every time literal, 199 loops, 7 guards. Helpers are 99.6 % of lines.

## Hot spots (code reading unless marked)

1. Every context-free prover call starts from an empty memo. `Sysc_prove.empty ()`
   (sysc_prove.ml:56) is built per `geq`/`equal` (491-503), and `extend` (70) drops the memo at
   every split. So each call re-normalizes both expressions; each `Sub` node costs two `ge0`
   (242-243), each a Farkas simplex in exact rationals (sysc_lin.ml:110-167) once quotient or
   monus atoms exist. Syndrome bases carry alias presences with 4 quotients each
   (`91728*(1 - (1 - (a/1480 - b/1480 + (b/1480 - a/1480))))`).
2. L3 matching issues failing prover calls pairwise. `next_read` (sysc_listing.ml:689-698)
   scans all unused reads with `canon b.lo = canon at || starts_at b at`, then scans them again
   with `proved_at`, which repeats the `equal` that `starts_at` just failed. `next_write`
   (699-708) falls back to all symbolic writes, then the whole pool. `tile.step` (712-733) adds
   one `equal` and one `geq` per step; `order` (672-680) runs for joined x taken pairs;
   `family` (746-749) proves two equalities per pool item. `canon` (655) re-prints the
   polynomial key on every use. Per scope: O(reads x steps x (reads + writes)) prover calls,
   nearly all failing.
3. K6 `batch_of` (sysc_keep.ml:257-265, used at 683): requests x batches, each a `same` that
   falls to `Sysc_prove.equal` when the keys differ (32). Mostly failing.
4. C6 dependences `check` (sysc_keep.ml:442-456): per cell, per earlier end, `after`
   (431-434) = `lit_diff`, else the prover. A block operand of 5,278 qubits or a 3,822-bit band
   repeats the same (start, end) pair once per cell. `add_end` (396-398) likewise.
5. Quadratic list appends: `extent` in c6_order (`join` = `x @ y`, sysc_keep.ml:471-473, folded
   over a sequence at 488 and over arms at 498) and `ends` in c6_span (1076, 1082, 1166).
   For a dispatch helper: 1,480 arms x half the total access list, about 0.5-1.2e9 list cells
   per frame helper and 2-6e9 per ladder, all through the major heap. `extent` is also
   recomputed at every nesting level (567, then `scope` recurses at 583-588).
6. C6 spans, one prover run per operation end (sysc_keep.ml:1239-1285), and for a failing end
   up to: plain, strong, stripped, shifted, 2^3 presence cases, each plain + strong. Trip-clock
   fits (1190-1236) prove every end of the body against the step, up to four runs each.
   Three `Sys.getenv_opt` per obligation (`span_tracing`, 1038).
7. `sum_classes` (sysc_prove.ml:210, 295-300): a bucket per bound key, newest first, never
   reset; `List.find_opt` tests `k = key || sum_bodies_equal` entry by entry, so finding an old
   class runs one `equal ~depth:6` per newer class, and this is repeated in every context
   because of item 1.
8. L1 `walk_line` routes as a list of string lists (sysc_listing.ml:100-102, 146): each CNOT
   scans the route with `List.mem`; one route of W+1 qubits per ladder arm gives W^2/2 string
   comparisons per arm, about 1.5e9 for X+Z and 2.5e9 with Y.
9. L1c `Css_prep.verify_y_plus` (css_prep.ml:24-72): 5,302 rows (3,822 checks, Y0, 1,479
   spectators) each pulled back through 453,389 gates as a list walk: 2.4e9 gate steps.
10. `gadget_body_for_export` (sys_ast.ml:1159-1209) copies a whole body; called per gadget by
    L1 (sysc_listing.ml:378), L3 (936), C6 footprints (sysc_keep.ml:315) and render
    (sys_ast.ml:1414).
11. Render: every printed index goes through `fold_pr` (sys_ast.ml:25-27) to
    `Canon_service.canon` (canon_service.ml:211-244; installed at qec_sys_staged.ml:24): tree
    copy, `enc` string, string-keyed memo, and on a hit still `tokenize` + `dec` (118-204); on
    a miss a pipe round trip to the Lean service (64-74). The encoder alone has about 2e5
    distinct literal times. `Artifact_io.without_comments` (artifact_io.ml:8-19) splits and
    re-joins the whole text.
12. L2: `equal` then `geq` on each row (sysc_listing.ml:552-553), `pp h`/`pp w` of every
    "more" row. `sample_violation` is bounded: fuel 200,000 per evaluation (sysc_prove.ml:419),
    sums cut at 100,000 terms, 200 trials; table values are random in 0..40, so nested sums are
    short. About 1 s per unproved entry at worst; the minutes are in the two prover runs before it.
13. `Phys` tables hash with `Hashtbl.hash` and compare with `==` (sysc_prove.ml:51,
    sysc_lin.ml:369-373, sysc_ir.ml:198-202): structurally equal but physically distinct nodes
    share a bucket. Not shown to be large here.

Answers to the questions in the brief:
- L1 reads each helper once per helper, not per call site (sysc_listing.ml:376-385).
- `sample_violation` cannot cost minutes by itself.
- L3 matching is quadratic in prover calls, and the fallback repeats a failed proof.
- Render does not concatenate strings quadratically (Buffer, sys_ast.ml:1226); its cost is the
  canonical-form service per index.
- The growing tables: `atom_expr`, `monus_atoms`, `div_atoms` are hash lookups (no
  degradation); `sum_classes` buckets are scanned with the prover (item 7).

## Proposals, in order

A. Timers first (owner has started): add `timed` around L1 (per helper), L2, L3 (per unit) in
   `listing_report`, a timer around `Sysc_keep.k6` at sysc.ml:403, and prover counters (calls,
   failures, Farkas runs, `sum_bodies_equal` calls, `Canon_service.ask` misses). Run the replay
   on an initg dump. This decides which of B-J matter.
B. One shared memo for the empty context in `Sysc_prove`.
C. Exact refutation before the prover: equal linear forms with different constants.
D. L3: canonical keys once per band; drop the duplicated `proved_at` pass after `starts_at`.
E. K6 verdict reuse inside the compile for the same physical (allocated body, listing body).
F. Linear `extent`/`ends` accumulation; `after` memo per (start, end).
G. C6 spans: literal fast path and dominance by an already proved end.
H. `sum_classes`: exact-key lookup first, memo of body comparisons.
I. L1: route membership by hash table; bit-sliced `verify_y_plus`.
J. Render: memo in front of `Canon_service.canon`; literal fast path.
K. Per-unit verdict cache on disk for the development loop.

Details, identical-output arguments, risks and tests are in the structured result.

## Measurements not made

- Split of the 950 s (initg) and of F's 11,644 s between K6, spans, L1, L2, L3.
- Share of K6 in each P6 unit time.
- Prover call counts and failure rate per caller; `sum_classes` bucket lengths.
- `Canon_service.ask` miss count and pipe time in render.
