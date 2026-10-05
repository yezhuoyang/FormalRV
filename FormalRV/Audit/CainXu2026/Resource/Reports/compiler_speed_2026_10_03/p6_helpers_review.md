# p6_helpers: adversarial review

Read-only. Nothing built or run except grep/sed over sources, logs and `grep -c` on the saved binaries.
Line numbers: working tree at 09:00-09:30 on 2026-10-03.

## 1. Is the main hot spot real? Yes, and there is better evidence than the analyst used

The analyst's argument ("nothing else runs inside the timer, so the remainder is K6+C6") is not valid as
stated: the scheduler has large unprofiled parts (barrier `summarize`, `emit`, `merge_exclusive`, ...).
The MB/s consistency is also weak: copy volume is E x 740 for every helper, so "time proportional to
bytes" is the same statement as "time proportional to E" and cannot tell a quadratic term from a linear one.

A differential between two runs does separate them:

- Run C's binary (built 18:54) predates commit dc302bb7 (19:05, "The compile sets the durations before P6,
  so the per-unit K6 checks dependences too"). In C `c6_durations` was None during P6, so `c6_order`
  (sysc_keep.ml:370-373) returned at once. K6 scope and the scheduler ran as today.
- Runs E and F run `c6_order` inside P6.

Remainder = P6 timer minus (placement + compress), c6_segment and span_of being nested inside those:

| unit | C remainder (no c6_order) | F remainder | added by c6_order | bytes copied by `@` | rate |
|---|---|---|---|---|---|
| logicalFrameX_ | 29 s | 117 s | 88 s | 11.6 GB | 130 MB/s |
| logicalFrameX_c | 32 s | 117 s | 85 s | 11.6 GB | 137 MB/s |
| logicalFrameY_ | 61 s | 288 s | 227 s | 27.8 GB | 122 MB/s |
| logicalFrameY_c | 56 s | 275 s | 219 s | 27.8 GB | 127 MB/s |
| logicalFrameZ_ | 42 s | 175 s | 133 s | 18.7 GB | 140 MB/s |
| logicalFrameZ_c | 52 s | 179 s | 127 s | 18.7 GB | 147 MB/s |
| logicalLadderX | 48 s | 227 s | 179 s | 34.9 GB | 195 MB/s |
| logicalLadderZ | 56 s | 435 s | 379 s | 56.0 GB | 148 MB/s |
| logicalLadderY | 73 s | 711 s | 638 s | 83.5 GB | 131 MB/s |
| encodeYPlus (no dispatch, 451,488 CNOT + 652 routes) | 41 s | 52 s | 11 s | 0 | - |

(C log lines for the helpers: compress 21-124 s, placement 26-108 s; F log 510-557.)
C ran contended and with an older scheduler, so its remainders are upper bounds for today's code.

Reading: c6_order costs about 11 s on the straight-line encoder (about 1.3-1.5 M accesses) and 85-640 s on
dispatch helpers of similar or modestly larger E. The dispatch-only path is `extent` (468-518) plus a
second linear pass over the same accesses. So the superlinear `join` (471-473, 488, 498) is the cause of
most of the added time. This is still inference, but from a controlled difference, not from elimination.

`initg` (binary 15:04, no c6_order at all: `grep -c 'starts before an earlier operation'` = 0) shows helper
times of 90-296 s, but that binary also had the slow scheduler (no clean memo), so it does not contradict.

## 2. Expected gain of H1: slightly optimistic

After H1 a helper keeps: profiled scheduling (143 s total), the non-c6 remainder (C: 449 s total, upper
bound), and c6_order's linear part (encoder rate, about 8 us per access, accesses visited twice:
sum E = 17.7 M, so up to about 280 s). Total 500-900 s, not 250-450 s. Saving about 1,800-2,200 s per
pass over the helpers.

## 3. unaryQROMSegCoh: the "same cause" claim is not supported

A patch operand is ONE access tuple (k, c, c+n) (sysc_keep.ml:401-407), not n tuples, so E for that unit
is thousands, and `@` copying is negligible. Remainder outside placement: C 2,976 s (no c6_order),
E 3,145 s, F 7,149 s. So about 3,000 s there is not c6_order at all, and the 4,000 s that appeared in F
came with 5483d6a4 (both arms of the merged dispatch checked). The per-cell loop in `check`
(442-456: `for c = lo to hi-1` with `after` -> `Sysc_prove.geq` per cell) is the candidate, not `extent`.
H1's "probably applies to unaryQROMSegCoh" should be dropped. Consequence: the "9,600 s rerun" figure
for listing_report is an upper bound (helpers about 2,300 s + at most 7,149 s; K6+C6 share of the latter
unknown, plausibly about 4,000 s).

## 4. Soundness per proposal

- H1: sound. `join acc (extent ...)` already evaluates `extent` on every child even after a None (strict
  argument), and `extent` has side effects (rep.not_compared at 421; Sysc_lin atom registration through
  `exact`; `c6_footprints`). The replacement must visit every child in order; `List.map` then concat does.
  Order of the result is the order `check`/`record` consume (568-570); same list, same judgement.
- H2: unsound as written.
  (a) `keep_asc` is also true when `listing_checks` is false (sysc.ml:377), and then `listing_report` is
      not run (sysc.ml:559-560). "Skip K6 in P6 when keep_asc" removes K6 entirely on that path.
  (b) The P6-time K6 compares the allocated body with P6's output; the rerun compares it with the final
      file's gadget body. Not the same object pair unless nothing in between touches bodies.
  (c) `keep` increments `kept` (sysc.ml:259-264), printed in the report line "K4, K5, K6 ... (%d unit
      comparisons)": the report changes even for accepted programs.
  Safer route to the same saving: leave P6 alone; when the units are kept ONLY because of
  SYSC_DUMP_LISTING, marshal `checked` with `lasc` as today but pass `{checked with lasc = []}` to the
  in-process `listing_report`. The compile then performs exactly the checks of a no-dump compile, and
  the dump still carries the units for replay. Only the "C6 dependences (within scopes)" report line
  (printed when lasc is non-empty, sysc.ml:93) disappears, as in a no-dump compile.
- H3: read-only-under-pack-calls verified (win_log/win_ok read only at 1952-1972, reset at 1945).
  Not verified: purity. `summarize` -> `hull_over` -> `clean`/`Gexpr.extremes`, `compress` -> `Sysc_lin.span_of`
  can register entries in tables that are not caches (sysc_lin.ml `div_atoms` 95, `prod_atoms` 96,
  `atom_expr` 578: first expression per key wins). For helpers (`dbase + q`) nothing is registered; for
  units with loops/calls at top level it may be. Skipping the call changes registration order.
  Restrict the guard's claim to "byte-identical on the corpus, to be shown by diff", or keep the
  summarize for non-helper units. Gain measured: 56 s compress + unprofiled list building.
- H4: sound; membership is the same predicate. Arithmetic supports about 45-60 s (1.3e9 polymorphic
  string compares + the encoder's routes). Under 0.3 % of the run.
- H5: sound if the memo also reproduces the exception path: `asc_key` raises `Changed`, propagated in
  k6_scope (refusal) and swallowed in c6_order (`try asc_key x with Changed _ -> None`, 542). Gain unknown.
- H6: (a) sound, a few seconds. (b) unverified: P5 rebuilds addresses, sharing may not survive.
- H7: sound; do first. Owner has already added `K6+C6 <unit>` (sysc.ml:79-83).
- H8: key list incomplete: `Sysc_schedule.c6_checked` (report "C6 capacity: %d scheduled segments"),
  `kept`, `last_body`, `ctx.spans`, `ctx.formals`, `Sys_ast.listing_tables` are also written during a
  unit's P6. No hit after any rebuild. Not verifiable by reading.
- H9: analyst does not recommend it; agreed.

## 5. Missed

1. The C-vs-F differential above (section 1).
2. After H1 the dispatch path still walks every access twice: `extent` at the parent scope
   (check + record, 568-570) and again inside each arm (`scope b lb`, 583-588), each time rebuilding the
   key string per site (`sp ^ ":" ^ String.concat ...`, 399) and `w @ r` per cell (455).
3. The non-c6 remainder (30-73 s per helper, 41 s for the encoder in run C) is K6 scope + unprofiled
   scheduler; nobody has split it.
4. Wall-clock caveat: C, E and F overlapped and the machine is short of memory; absolute rates are soft.
5. A zero-code check of the GC hypothesis: one helper-only replay with a larger `space_overhead`
   (OCAMLRUNPARAM o=...) would show how much of the c6_order time is major-GC work. Output-identical.
   Costs memory, so not on this machine while a compile runs.
