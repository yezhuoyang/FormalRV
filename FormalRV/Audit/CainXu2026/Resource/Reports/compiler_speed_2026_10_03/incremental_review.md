# Adversarial review: dimension "incremental" (I1-I8)

Read-only review. Nothing was run except grep/ls on logs. Line numbers are of the working tree on
2026-10-03 (sysc.ml has shifted about +4 lines against the analyst's citations).

## Three findings that change the picture

### A. The checkers are NOT isolated from the emitter (breaks the I2/I4/I1 argument)

The analyst argues: `Sysc_prove` is referenced only by `sysc_keep.ml` and `sysc_listing.ml`, and no
emitting module references those, so an edit confined to those three files cannot change a byte.
The reference graph is right (grep: `Sysc_prove.|Sysc_keep.|Sysc_listing.` occur only in sysc.ml,
sysc_keep.ml, sysc_listing.ml). The conclusion does not follow, because the checkers run before and
between the emitting passes and write the same mutable `Sysc_lin` tables P6 reads:

- K4/K5/K6 compare with `ck = Sysc_lin.canon_key (fold e)` (sysc_keep.ml:31-32); `canon_key` is
  `pkey (poly e)` (sysc_lin.ml:630) and `poly` registers atoms: `atom` writes `atom_expr`
  first-wins (sysc_lin.ml:581-583), `opaque` numbers nodes by arrival (sysc_lin.ml:588-592).
- C5 calls `Sysc_lin.geq` (sysc_keep.ml:783, 832, 840), also `poly`. Lines 832 and 840 are reached
  only when the earlier `Sysc_prove.geq`/`equal` attempts fail (the `||` chain at 783-842), so the
  set of registrations depends on the prover's power.
- K6 runs inside the P6 loop after each unit (sysc.ml:403-404); K4, K5, C5 run before P6
  (sysc.ml:265, 283, 289).
- P6 reads those tables: `clean` = `Sysc_lin.normalize (simplify_exact ...)` (sysc_schedule.ml:549),
  and `normalize` rebuilds from `atom_expr` (sysc_lin.ml:643) in `Mono` key order, where opaque keys
  are `"#<arrival id>"`. sysc.ml:393-395 says on purpose: "Sysc_lin's atom table is not a cache: it
  is kept".

So a change in sysc_keep.ml, a change of prover power in sysc_prove.ml, or an environment switch of
a report-only check (`SYSC_C5=off`, `SYSC_C5_UNITS`, `SYSC_C5_STRONG=off`: sysc_keep.ml:790, 833,
951-953) changes the registration history P6 sees. Whether that ever changes a byte is an empirical
question (it needs the same atom key reached first through a structurally different expression, or
an opaque node, i.e. a sum/product above 256 monomials). It is the same family as the bug recorded at
docs/design/QEC_TO_SYS_PASSES.md:718-720. The analyst flags this history for I3/I5 but states I2 and
I4 as clean; they are not.

Cheapest experiment that already exists: compile the 66-example corpus and GE2021 with `SYSC_C5=off`
and with the default, and `cmp` the `.sysprog`. Equal output is evidence (not proof) that checker
history does not leak. A structural fix is to run every checker call (K4, K5, C5, K6) on its own
instance of the Sysc_lin tables (atom_expr, node_ids, poly_memo, simp_memo, exact_memo, fact_memo,
div_atoms, prod_atoms, farkas_memo, separated_memo, split_memo swapped together; swapping atom_expr
without poly_memo would make `normalize` fall back to `Var key`, sysc_lin.ml:643). That is itself a
change of today's history, so it needs one corpus re-baseline.

### B. The ">3 h listing checks" of run F is very likely the dump-only K6 pass, not the five checkers

Wall arithmetic from the logs (file times, stage lines):

| run | start (stdout created) | end (stderr mtime) | sum of stage timers to P7 scope | left for listing checks |
|---|---|---|---|---|
| C | 18:54 | 23:52:42 (L2 refusal) | ~290 + 5,238 + 11,317 + 74 = ~16,900 s | ~1,000 s for spans + L1 + L2 |
| E | 20:28 | 01:43:53 (span refusal) | ~290 + 5,910 + 9,956 + 68 = ~16,200 s | ~2,700 s for spans |
| F | 00:29 | last log write 05:28, stopped ~08:43 | 17,936 s | > 11,700 s, no line printed |

Only run F set `SYSC_DUMP_LISTING`, which makes `keep_asc` true (sysc.ml:377) so `lasc` is non-empty
and `listing_report` runs the K6 loop first (sysc.ml:72-83). That pass is not a repeat of the K6
inside P6: `listing_report` sets `Sysc_keep.c6_gadgets := file.gadgets` (sysc.ml:67), which is `[]`
during P6, so only here do calls have footprints (`footprint_of`, sysc_keep.ml:310-368; `extent` for
a call, 499-517) and get compared cell by cell: `check` loops over every cell of a band up to 65,536
(sysc_keep.ml:442-456) and each (start, end) pair without a literal difference is a
`Sysc_prove.geq` (sysc_keep.ml:431-434). A call of an LP24 helper has a footprint hull of about
n = 5,278 data cells plus up to 3,822 ancilla cells, so one scope costs
(calls) x (cells) x (stored ends) prover or lit_diff steps.

Consequences:
- A plain compile (no dump) never runs this check and prints no "C6 dependences" line
  (sysc.ml:93-95). A replay from a dump always runs it. The two reports differ; the replay verdict
  is the stronger one.
- The analyst's hot spot 5 is right in direction but understated ("runs K6 a second time"); it is
  probably the whole stall. The gain claimed for running "five checkers side by side" (I4) and for
  caching checkers (I6) is therefore unknown: in a dump/replay the critical path is this one pass,
  and without it the other checks took 17-45 min in runs C and E.
- Not proved: no per-unit K6+C6 line (>= 1 s, sysc.ml:83) was printed in run F, which fits "stuck in
  one unit" but I cannot tell which unit, and run F's binary may predate that line. Measurement
  needed: replay the run-F dump with SYSC_PROFILE=1 and read the first `K6+C6` lines.

### C. The "P6 <unit>" timer includes K6 and C6 dependences

sysc.ml:391-405: the timed closure runs `Sysc_schedule.unit_` and then `Sysc_keep.k6`, which runs
`c6_order` (sysc_keep.ml:599-602, durations set at sysc.ml:380). The per-unit profile line accounts
for little of the unit time: unaryQROMSegCoh 7,908 s with "segment placement 759.0 s" (log 646-647);
logicalFrameX_ 119.49 s with "footprint compress 1.6 s, segment placement 0.6 s" (log 510-511).
So ~7,150 s and ~117 s are outside every `prof` category: unprofiled scheduler code or K6+C6. Which
is not measured. It matters for I5: K6 is checker code, so a P6 cache keyed by EMIT alone would skip
a check after a prover edit.

Also: the same unit took 9,762 s (run C), 5,792 s (E), 7,908 s (F) and C5 took 5,238 / 5,910 /
6,947 s. Runs C, D, E, F overlapped in wall time and the heap is 6.5-10 GB per run, so contention
or paging is in every number of the profile. Measurement needed: one compile alone.

## Verdicts

| id | verdict | short reason |
|---|---|---|
| I1 | SOUND_BUT_DOUBTFUL_GAIN | harmless header; but the EMIT/CHECK split by file is not a valid invalidation rule (finding A), and emission-affecting env switches are not in it |
| I2 | UNSOUND_OR_CHANGES_OUTPUT (as justified) | byte identity is not implied by the reference graph (finding A); report differs from a plain compile (finding B). Usable with a confirmation compile off the critical path |
| I3 | SOUND_BUT_DOUBTFUL_GAIN | saves < 270 s of ~5 h; global list misses independent_binders, family_binders; history caveat acknowledged by analyst |
| I4 | SOUND_BUT_DOUBTFUL_GAIN | C5 beside P6 saves 1.9 h wall only with ~17 GB free and changes P6's Sysc_lin history (same as SYSC_C5=off); the five-checker split is bounded by the K6 pass |
| I5 | UNSOUND_OR_CHANGES_OUTPUT (as specified) | wrapped region contains K6 but key is EMIT only; key misses binder tables and env switches; fixable; helper gain plausible |
| I6 | UNVERIFIABLE | no per-checker time exists; after a prover edit every entry is invalid; K6 key must include c6_gadgets-derived footprints |
| I7 | SOUND_AND_LIKELY_EFFECTIVE | stderr only; partly already present (sysc.ml:79-83, sysc_keep.ml:1337-1342); must add a K6 split inside the P6 loop |
| I8 | SOUND_AND_LIKELY_EFFECTIVE | development tool; K6 selection is the valuable part given finding B |

## Details per proposal

### I1
- Sound as a header. `Marshal ... []` keeps sharing and the dump already round-trips.
- EMIT = "everything except sysc_prove, sysc_keep, sysc_listing" is not a correct statement of what
  can affect the listing (finding A). Use it as a necessary condition only.
- Missing from the header: environment switches read at emission or check time:
  FORMALRV_DECLARED_STEPS (sys_ast.ml:555), FORMALRV_STREAM_DECODE (sys_ast.ml:424),
  FORMALRV_BACKGROUND (sys_ast.ml:426), SYSC_CLEAN_MEMO (sysc_lin.ml:527, sysc_schedule.ml:546),
  SYSC_C5*, SYSC_KEEP_REPORT (turns K4/K5/K6 refusals into log lines, sysc.ml:263), --opt list,
  --maintenance. Run F ran with SYSC_KEEP_REPORT=1 (its log has `[c5]` lines); it has 0 `[keep]`
  lines, so no K refusal was suppressed there.
- TYPES must be the transitive closure (Sys_ast reaches Qppm_ast via `S.CSrc`, Sysc_machine reaches
  the factory declarations); digesting the .cmi of the closure is safer than a file list.

### I2
- What holds: the replay runs the same listing_report on the same value.
- What does not hold: "the dumped listing is the value the fixed binary would emit". See finding A.
  A later straight compile with the fixed compiler may not reproduce the installed bytes, which the
  repository rule (generated stages are OCaml-generated) makes visible later.
- Report: a replay prints "C6 dependences ..." and runs the footprint K6; a plain compile does not
  (sysc.ml:93-95). "print the full report exactly as bin does" is false unless the plain compile is
  defined as the dump run.
- K4, K5, C5 verdicts in the report would be those of the old prover.
- Safe use: install from the replay now, start one straight compile with the final compiler in the
  background, `cmp` when it ends. That removes the 6-8 h from the critical path without relying on
  the unproved claim.

### I3
- Globals read after K5 that the analyst's tuple omits: `Sysc_expand.independent_binders` and
  `family_binders` (filled in P2 at sysc_expand.ml:714, 833, 957; read by P6 at
  sysc_schedule.ml:1194, 1204, 1238). Omitting them changes the schedule silently, not as a refusal.
- `Sysc_expand.round_room` is a closure (sysc.ml:205); it cannot be marshalled and must be rebuilt.
- Marshal the Hashtbls themselves, not key lists re-inserted (fold order of lrecursive, sysc.ml:549).
- Heap is 3.7 GB at K5; write + read of that dump is not free, so the net saving is below 270 s.

### I4
- C5 in its own process removes C5's `Sysc_lin.geq` registrations from the P6 process. That is a
  history change for the emitter (finding A), identical in kind to `SYSC_C5=off`.
- Refusal order today is K6, C6 spans, L1, L2, L3 (sysc.ml:72-124); the analyst lists four.
- Memory: 6.5 GB + 9.9 GB; the user's notes record two OOM crashes of this machine.
- The checker split is worth it only for getting the cheap verdicts (spans, L1, L2, L3) without
  waiting for the footprint K6 pass.

### I5
- K6 (checker code, calls Sysc_prove via c6_order) is inside the wrapped region sysc.ml:391-405; the
  entry must be keyed by CHECK as well, or K6 re-run on a hit; `kept` (sysc.ml:261) must still be
  incremented for the report line at sysc.ml:574.
- Key misses: membership of the unit's binders in independent_binders / family_binders; env
  switches; `Gexpr.tight_division`; `decoder_bw_bound`; for recursive units `Sysc_alloc.recursions`.
- Value must restore: ctx.spans/ctx.formals, live_peaks, last_peaks, last_symbolic, footprints,
  windows, contract_services (sysc_schedule.ml:1949-1985) and tables registered at
  sysc_schedule.ml:977-978. The analyst lists these.
- sum_counter rule is right and renaming is not an option: names enter monomial order.
- Unit order in run F: helpers are interleaved with program-dependent `synthItem*` units from the
  first position (log 511-557), so "helpers hit in every LP24 compile of any program" also needs
  those units to create no rv_trip/rv_step names. Not measured.
- A hit skips the unit's Sysc_lin registrations: history again; verify mode is mandatory.

### I6
- No evidence which checker is slow; finding B says the footprint K6 pass. Its key needs every
  callee's listing body (footprint_of walks callee bodies through c6_gadgets), not just "callee
  footprints" from P6.
- L3's `rv_l3_<N>` counter is program-wide (sysc_listing.ml:646-647): correct to keep L3 whole.

### I7
- Already in the tree: per-unit K6+C6 line in listing_report (sysc.ml:79-83) and per-unit C6 spans
  line (sysc_keep.ml:1337-1342). Still missing: per-unit C5, L1/L2/L3 totals, and above all a
  separate timer for `unit_` versus `k6` inside the P6 loop (sysc.ml:402-404).

### I8
- Sound. `c6_spans ~only` exists; L1 `templates` and L2 `demand` have no selector today. Add K6
  selection (filter `lasc`), and print "partial" plus a non-zero exit.

## Hot spots the analyst missed

1. Footprint K6 / C6 dependences in listing_report when the allocated units are kept
   (sysc.ml:67, 72-83; sysc_keep.ml:442-456, 431-434, 499-517). Likely the entire >3 h of run F.
2. K6 + C6 dependences inside the per-unit P6 timer (sysc.ml:402-404); ~7,150 s of
   unaryQROMSegCoh's 7,908 s is outside every profiled category.
3. Report-only checks feed the emitter's tables (finding A), including through env switches.
4. Overlapping full compiles: C5 5,238-6,947 s and unaryQROMSegCoh 5,792-9,762 s for the same input
   across runs C/E/F.
5. Dump mode keeps every allocated program alive through P6 and the checks (heap 9,954 MB in F
   against 6,545-7,526 MB in C/E).
6. Emission-affecting environment switches are in no key or header.
