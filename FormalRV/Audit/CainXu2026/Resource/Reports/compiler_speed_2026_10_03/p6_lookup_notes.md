# p6_lookup: P6 of unaryQROMSegCoh (7,908 s)

Read-only study. Nothing was run. Paths are under C:\Users\yezhu\Documents\FormalRV\compiler\lib unless stated.
Log: FormalRV\Audit\CainXu2026\Resource\System\Full\staged_compile_f_stopped_in_listing_checks.stderr.log
(the file named staged_compile_f.stderr.log was renamed while I worked).

## What the profile proves

- f log 646-647: `clean calls 10064, clean memo hits 6428, segment placement 759.0 s`; `P6 unaryQROMSegCoh 7908.13 s`.
- prof_report prints every category >= 0.5 s (sysc_schedule.ml:522-532). So clean, span_bound, callee_span,
  relative_span, pack, period bound, pipeline, c6_segment, footprint* were each under 0.5 s.
- 7,149 s is in no category.
- The per-unit timer is not P6 alone: sysc.ml:387-401 wraps `Sysc_schedule.unit_` AND `Sysc_keep.k6`
  (K6 operation keep + C6 dependence order, sysc_keep.ml:599-605) in one `timed_hook`.
- Same unit in earlier runs: c log 1173-1174: segment 6785.3 s of 9761.76; e log 1115-1116: 2647.7 of 5792.22.
  Remainder outside segment placement: C 2,976 s, E 3,145 s, F 7,149 s.
- sysc_schedule.ml was not committed between E (start 20:28) and F (start 00:29); last commit 20:03.
  Counters are identical (10064 / 6428). Segment placement still went 2647.7 -> 759.0 s.
  Runs overlapped (C 18:54-23:52, E 20:28-01:43, F from 00:29). So wall time carries a >= 3.5x contention
  factor; absolute numbers are not comparable between runs.
- sysc_keep.ml did change between E and F: 7ef09df7 (21:52), 73382dd2 (21:56), 5483d6a4 (22:11,
  "C6 dependences check the branches P6 merged into a dispatch"). The remainder more than doubled although
  F was the less contended run.
- Size is not the cause: qclaPLevel has 854 source lines, 84 merges, 14 magic, requires with quantifiers,
  5141 clean calls, and takes 4.53 s (f log 562-563). unaryQROMSegCoh: 873 lines, 85 merges, 7 magic,
  5032 clean calls per pass (two passes), 7,908 s.

## What differs in this unit (source: CainXu2026.qec/unaryQROMSegCoh.qec)

- self-recursive (lines 428, 491): `unit_` schedules the body twice (sysc_schedule.ml:1916 and 1948).
- body is `for rv_g0 < [d>=1]` + `for rv_e0 < [d=0]`: merge_exclusive (1742-1754) turns it into one
  `Cases` on the rank presence; K6 and C6 handle that pair specially (sysc_keep.ml:659-671, 523-539).
- 42 `alloc LogicalAncilla` (a 5278-qubit patch each), 170 `alloc ancilla`, 8 guards.
- requires with quantified clauses over `m/segLen`, `m%segLen` (quotients by a symbolic divisor).

## Inference (code reading, not measured)

1. C6 order inside K6, per cell, with an unmemoized prover.
   - sysc_keep.ml:442-456 `check`: for every cell c in [lo, hi) (up to 65536), for every earlier end e,
     `after start e`.
   - 431-434 `after`: `lit_diff`, else `Sysc_prove.geq start e`.
   - sysc_prove.ml:491-495 `geq` starts from `empty ()` (line 56: a fresh poly memo), so both clock
     expressions are re-normalised on every call; every `Sub` node costs two `ge0` (238-248), each a
     rational simplex (132-139 -> sysc_lin.ml:110-167); a goal not proved outright splits to depth 8 (368-411).
   - A patch release is one access of 5278 cells: 5278 identical prover calls when request and release are in
     segments whose bases differ by a symbolic span (e.g. across the self calls).
   - Before 5483d6a4 the top-level pair did not match the listing's `Case`, so the body was skipped
     ("a control statement ... the listing does not have"). After it, both arms are checked (523-539, 583-588).
     This matches the E -> F growth of the remainder.
2. `extent` (468-518): `join` is `x @ y` inside a left fold (471-473, 488, 498): quadratic in accesses;
   the fold also keeps going after a `None`.
3. Segment placement (759-6785 s for a unit with few operations): the only prover entries are
   `accesses` -> `Sysc_lin.split` -> `exact` under facts (sysc_lin.ml:385-444) and `separated` (339-350).
   Costs there: `two_facts` is quadratic in the fact list and allocates a Hashtbl per `merge` (26-29, 178-194);
   `lemmas` (452-507) is rebuilt for every form that reads a quotient, with a simplex per quotient and per
   pair of quotients, and only the final verdict is memoized (197-211); `geq_by` re-parses both signature
   strings on each call (49-59, 332-334); every memo is stamped with `facts_gen`, which `with_facts`
   increments on entry and on exit (213-218).
   I could not identify which of these dominates in this unit.
4. E's and C's remainder (~3,000 s, contended) is not explained by reading. Candidates: K6 scope,
   `with_more_facts`/`instances` (sysc_schedule.ml:1166-1172, sysc_lin.ml:312-329), the recursion's closed
   form (1919-1938, `Sysc_lin.equal` -> `Index_equivalence.equal`), or contention.

## Timers to add (all behind SYSC_PROFILE=1; no output change otherwise)

- T1 sysc.ml:398-400: three timed_hooks: "P6 sched <unit>" around `Sysc_schedule.unit_`,
  "K6 scope <unit>" around `k6_scope` (sysc_keep.ml:600), "C6 order <unit>" around `c6_order` (602).
- T2 sysc_keep.ml c6_order: counters per unit: cells checked, `after` calls, lit_diff answers,
  `Sysc_prove.geq` calls and seconds, `extent` seconds.
- T3 sysc_schedule.ml inside flush: prof "accesses" (1394, 1514), "ready" (1404), "route_bound" (1405),
  "place" (1418-1430), "record" (1438), "late move" (1544-1582), "emit" (1584).
  Outside flush: prof "with_more_facts" (1166), "barrier summarize" (1609), "merge_exclusive" (1879),
  "recursion pass 1" (1916), "recursion closed form" (1919-1938).
- T4 sysc_lin.ml: counters and seconds for provable_ge, two_facts, lemmas (452), farkas (110);
  hits/misses of separated_memo, split_memo, farkas_memo; printed from prof_report.
- One measurement decides: T1 on a one-gadget input holding unaryQROMSegCoh, alone on the machine.

## Proposals (ids as in the structured output)

A profile split; B memo of `after`; C linear `extent`; D context-free poly memo in Sysc_prove;
E Sysc_lin lemma cache + cheaper merge/sig_terms; F no footprint logging without pack-calls;
G one placement for the two passes of a recursion.
Rejected: treating a magic block's 5278 point accesses as one span (changes the prover queries
`separated` is asked, so the same answers are not guaranteed).
