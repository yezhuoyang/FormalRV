# Incremental compilation of qec_sys_staged: notes (key: incremental)

Read-only study. Nothing was run except grep/sed on sources and the run-F profile log.
PROFILE = read from `FormalRV/Audit/CainXu2026/Resource/System/Full/staged_compile_f.stderr.log`.
CODE = inferred from reading the code.

## 1. Where the time goes (run F, PROFILE)

| Stage | Wall | Log line |
|---|---|---|
| P1 admit | 1.4 s | 10 |
| P2 expand | 112 s (synthItemZ21 46 s, synthItemZ5 42 s, qclaInitG 7 s) | 79 |
| C2 templates | 39 s | 93 |
| P4, C4, K4, C4 bounds | 11 + 59 + 0.6 + 14 s | 262-265 |
| P5 allocate, K5 | 23 + 9.6 s | 268-269 |
| **everything up to K5** | **about 270 s** | |
| C5 allocation (report only) | 6,947 s | 270 |
| P6 schedule (83 units) | 10,678 s | 676 |
| - unaryQROMSegCoh | 7,908 s | 647 |
| - 11 LP24 helper units | 2,960 s | 500-560 |
| - the other 71 units | about 50 s (program 19 s) | |
| P7 scope | 41 s | 678 |
| listing checks (K6 again, C6 spans, L1, L2, L3) | more than 3 h, not finished | no line yet |

So about 99% of a full compile is three blocks that all start from the P5 result:
C5, P6 and the listing checks. P1 to K5 is under 5 minutes.

Not in the log (measurement needed): C5 per unit; each listing checker separately; K6 inside P6.

## 2. What exists today

- `SYSC_DUMP_LISTING=path` (sysc.ml:546-554): Marshal of `(checked, file, tables, explicit_maintenance)`
  written after P7 scope and BEFORE the listing checks. `checked.lasc` holds the allocated units
  (kept only when a dump is asked for, sysc.ml:373).
- `compiler/test/sysc_listing_replay.ml`: reads the dump, runs `Sysc.listing_report` (all of K6, C6
  spans, L1, L2, L3). Only selector: `SYSC_REPLAY_SPANS=a,b` (C6 spans of named units, line 30-43).
  `SYSC_RENDER=path` renders the dumped listing.
- `SYSC_C5_UNITS=a,b` (sysc_keep.ml:950-952), `SYSC_C5=off`, `SYSC_C5_STRONG=off`.
- `--dump DIR` (bin/qec_sys_staged.ml:47-54): pretty text of VPC/VSC/ASC. Text only, for reading;
  nothing can restart from it. It also sets keep_ir, which keeps every IR alive (memory).
- No per-unit option for P6, no stop-after, no start-from.
- A side effect of the dump: with `SYSC_DUMP_LISTING` set, `lasc` is non-empty and `listing_report`
  runs K6 (and C6 dependences with footprints) a second time on every unit (sysc.ml:70-79). Without
  the dump that loop is empty. Run F therefore does more checker work than a plain run.

## 3. Facts that make incremental work sound (CODE)

F1. `Sysc_prove` is referenced only from `sysc_keep.ml` (52 uses) and `sysc_listing.ml` (19 uses).
    `grep -c 'Sysc_prove\.'` is 0 in sysc.ml, sysc_expand, sysc_alloc, sysc_schedule, sysc_opt,
    sysc_syscall, sysc_check, sysc_templates, sysc_lin. `sysc_schedule/alloc/expand/opt` do not
    reference `Sysc_keep` or `Sysc_listing`, and neither checker module assigns a hook ref of an
    emitting module. So an edit confined to sysc_prove.ml / sysc_keep.ml / sysc_listing.ml cannot
    change any byte P1..P7 emit. It can only change verdicts.
F2. The checkers' verdict functions read only: the listing, the ASC units, the machine, the code,
    the .qec, the tables, `explicit_maintenance` (exactly the dump's content) plus env knobs.
F3. P5 is unit-relative: frames are the formals rv_anc / rv_is / rv_ic (sysc_alloc.ml:301-304), not
    program-wide addresses. A unit's placement reads its callees' `widths`, formals and `framed`
    only (sysc_alloc.ml:68-78, 256-261).
F4. C5 of a unit reads: the ASC unit, its `requires`, `width_of`/`formals_of`/`framed` of the
    callees it calls, `helper_width` (sysc_keep.ml:740-741, 856-870, 959-968). No other unit.
F5. P6 of a unit reads, per callee: `ctx.spans`, `ctx.formals`, `footprints`, `windows`,
    `live_peaks`, `last_peaks`, `last_symbolic`, `contract_services`; per unit: `frame_facts`,
    `Sysc_alloc.recursions`, `Sysc_expand.unit_requires`, budget, machine, option refs
    (sysc_schedule.ml:640-643, 811-825, 874-895, 1085-1087, 1214, 1888-1987).
    `ctx.counter` is per unit: `{ ctx with helper = ... }` copies the record (sysc_schedule.ml:1891),
    so rv_batch/rv_lb/rv_present count from 0 in every unit.
F6. C6 spans of a unit reads the unit's listing body and each callee's `gformals`, `gspan` and (for
    a recursive callee) its closed form (sysc_keep.ml:1337-1369). L2 reads the unit's .qec gadget
    and listing body only (sysc_listing.ml:529-573). L1 reads one helper body (376-385). L3 reads
    callee summaries `uw/ur` bottom-up (931-956). K6 reads the unit's ASC and listing bodies and the
    callees' footprints (sysc_keep.ml:310-368, 599-604).
F7. OCaml 4.14.1 (ocamlenv.sh): no domains. Native Windows: no `Unix.fork`. Threads do not run
    OCaml code in parallel. Parallelism = `Unix.create_process` of the same exe + Marshal files.
F8. Marshal with flags `[]` refuses closures, and the dump already round-trips, so the dumped types
    hold no closures. Such a dump is readable by any binary whose TYPE definitions are the same;
    it does not need the same binary. Marshal is unchecked, so the reader needs a guard (P2 below).
    One Marshal call keeps sharing inside the value: dump everything as one tuple.

## 4. Global mutable state that threatens per-unit caching

| State | Where | Problem | Handling |
|---|---|---|---|
| `sum_counter` (rv_trip<N>, rv_step<N>) | sysc_schedule.ml:40-41, 1683, 1822 | program-wide; names reach the emitted spans/periods; a unit's names depend on how many sums earlier units made | cache value stores (entry, exit, used); a hit needs used = 0 or entry equal; on a hit set the counter to cached exit |
| `Sys_ast.listing_tables` | sys_ast.ml:549; P2 sysc_expand.ml:407-412, 1662-1664; P6 sysc_schedule.ml:977-978 (first registration wins) | P6 registers `<t>Step` on first use; later units read it | key = contents of tables the unit names; value = tables it registered; replay registrations on a hit |
| `Sysc_lin.atom_expr`, `node_ids`, `div_atoms`, `prod_atoms` | sysc_lin.ml:578, 588, 95-96 | kept across units on purpose (sysc.ml:389-391). `normalize` rebuilds from the FIRST expression registered per key (639-656); opaque atoms are numbered by arrival (`#id`, 588-592) and the number enters monomial order | the one real risk for byte identity: see R1 |
| `Sysc_prove.atom_expr`, `monus_atoms`, `div_atoms`, `pow_atoms`, `arr_atoms`, `tmax_atoms`, `sum_classes` | sysc_prove.ml:48-49, 97, 115-118, 210 | checker side only; can change which goals are proved, never what a proof means | verdict cache per unit; compare reports once (R2) |
| memos: `clean_memo`, `split_memo`, `dominates_memo`, `farkas_memo`, `separated_memo`, `exact_memo`, `poly_memo`, `simp_memo`, `fact_memo`, `key_memo`, `vars_memo`, fold caches | sysc_schedule.ml:266, 545; sysc_lin.ml:197, 339, 375, 383, 526, 579, 637 | pure caches; several already reset per unit (sysc.ml:392-396, sysc_schedule.ml:1889-1890) | none |
| `Sysc_schedule.footprints/windows/live_peaks/last_peaks/last_symbolic/contract_services`, `ctx.spans/formals` | sysc_schedule.ml:430-436, 687-699, 1019 | this IS the callee summary | part of key (callees) and of value (this unit) |
| `Sysc_schedule.c6_checked`, `kept`, `Sysc_keep.c6_report`, C5 report | sysc_schedule.ml:466; sysc.ml:255, 284; sysc_keep.ml:597 | report counters accumulate | value stores the per-unit delta and open messages in order |
| `Sysc_alloc.recursions`, `Sysc_expand.unit_requires/port_groups/family_conditions/explicit_maintenance`, option refs | sysc_alloc.ml:124; sysc_expand.ml:84, 90, 413, 570 | set before P6, read by P6/P7/checkers | save in the post-P5 dump; per unit, the unit's own entry goes in the key |
| `Sysc_listing.binder_counter` (rv_l3_<N>) | sysc_listing.ml:646-647 | names in L3 summaries and report text | L3 cached as one whole, or key on entry counter as for sum_counter |
| `Sysc_opt.peel_counter` | sysc_opt.ml:182 | only with `--opt peel-first`, before P4 | upstream of the cache point, no issue |
| `Sys_ast.loop_ends/loop_starts` (ephemeron, physical keys) | sys_ast.ml:592-598 | lost by Marshal | not used by sysc*.ml (grep: no hit) |
| Canon_emit / Canon_service | canon_emit.ml:11-19 | external Lean normaliser decides printed spelling | its exe digest goes in the render key |

R1 (byte identity of P6 under a cache, a dump restart or a worker). P6's decisions go through
`Sysc_lin`. Its atom tables are history-dependent in two places (first-registered expression, arrival
number of opaque nodes). The design doc records one past bug of this family
(docs/design/QEC_TO_SYS_PASSES.md:718-720, "a node's form ... never depends on where it was first
met"). A cache hit, a restart from a dump, or a worker process changes that history. Two ways to
make identity a guarantee instead of a hope:
  (a) verification mode: `SYSC_CACHE=verify` recomputes on a hit and compares the Marshal digests
      of cached and fresh result; run it on the 66-example corpus and once on CainXu overnight;
  (b) make each unit's P6 start from a canonical state: reset the four `Sysc_lin` tables at the
      top of `Sysc_schedule.unit_` (before `with_facts`, line 1899). If the corpus output is
      byte-identical with the reset, history never mattered and the guarantee is structural from
      then on. If it differs, today's output already depends on unit order, which the owner
      should know about. Note `normalize` falls back to `Var k` for an unknown key
      (sysc_lin.ml:643), so a stale key after a reset would show as a scope error, not silently.
Until (a) or (b) is done, the P6 unit cache must ship with verify mode available.

R2 (checker verdicts). A "proved" from any prover state is a valid proof of the same goal. State
can only change completeness (a goal proved in one order, open in another). The emitted listing
never depends on it.

## 5. Proposals, in the order I would do them

### P1. Per-stage source digests instead of "same binary"
dune rule generates `sysc_build_id.ml` with two digests: EMIT = Digest of the sources in the
ocamldep closure of P1..P7 emission (everything `Sysc.compile_shared` reaches except sysc_prove,
sysc_keep, sysc_listing) and CHECK = Digest of sysc_prove + sysc_keep + sysc_listing + sysc_lin +
gexpr. TYPES = Digest of the files that define the marshalled types (gexpr.ml, sysc_ir.ml,
sys_ast.ml, qec_ast.ml, code.ml, sysc_machine.ml, requires.ml, sysc_alloc.ml).
Every dump and cache entry starts with (format version, TYPES, EMIT, CHECK as relevant, OCaml
version, word size). A reader refuses a dump whose TYPES differ.
By F1, a dump whose EMIT equals the running binary's EMIT is exactly what this binary would emit.

### P2. Finish from the listing dump: no final recompile after a checker/prover change
Add to the dump the pre-listing report lines (c2 numbers, n_vsc, c6_checked, kept, c5 report,
bounds, family_conditions, unverified, side conditions: sysc.ml:557-581) and the target options.
`sysc_listing_replay dump -o out.sysprog`: checks TYPES and EMIT, runs `listing_report`, and on
acceptance renders and writes the artifact with the full report.
Applies today: run F's dump plus a compiler whose diff to run F's is confined to the three checker
modules gives the installed artifact with no recompile. K4, K5, C5 and the P6-time K6 were run by
the old prover; K6 is re-run by the replay (lasc is in the dump). K4/K5/C5 need P3's dump A to be
re-run with the new prover (5 min of P1..K5 otherwise).

### P3. Dump A after K5, and `--from-dump`
Insert after sysc.ml:282 (K5 done, before C5 at 284), one Marshal tuple:
  header (P1), machine, opts, maintain, spec_text digest + declarations inputs, adm (code, file f,
  data_family, data_blocks), al (aunits, unit_widths), extents, n_vsc, !kept, c2 report record,
  bounds, and the globals of section 4 row 7: unit_requires, port_groups, family_conditions,
  explicit_maintenance, y_plus_memo is not needed, Sysc_alloc.recursions, listing_tables.
`qec_sys_staged --from-dump A` re-enters compile_shared at line 283 after restoring those globals
and re-running lines 272-276 (frame_facts) and 331-353 (option refs, contract_services).
Restart points: C5 change, P6 change, checker change all start here (270 s saved per run, and the
~3.7 GB of P2..P5 work is not rebuilt). A `--stop-after P5|P6` flag gives the matching exits.
Identity: same binary, same values, sharing kept by Marshal; subject to R1.

### P4. Run the independent blocks as separate processes
From dump A: process 1 = C5 (report only), process 2 = P6 + P7 scope + dump B.
From dump B: K6-again, C6 spans, L1, L2, L3 as five processes (`SYSC_REPLAY_ONLY=k6|spans|l1|l2|l3`
in the replay tool; `listing_report` split into five functions returning (lines, refusal option);
the parent prints them in today's order and raises the first refusal in today's order).
Wall on run F: 270 + max(6,947, 10,678) + max(checkers) instead of 270 + 17,625 + sum(checkers):
1.9 h less before the listing checks, and the checks cost their slowest one instead of their sum.
Memory: C5 grew the heap from 3.7 to 6.5 GB, P6 to 9.9 GB; with the two in parallel budget
about 17 GB. This machine had under 1 GB free during the study, so P4 only helps when no other
compile is running.

### P5. Per-unit result cache for C5 and P6 (the "local change" case)
Key function: a structural Merkle digest of idx/prog with a physical-identity memo (linear in the
DAG, independent of sharing; never print or Marshal with No_sharing: trees are exponential,
sysc.ml:17-18).
C5 key(U) = CHECK, env SYSC_C5_STRONG, helper_width, digest(ASC U), digest(requires U), and for
each callee named in U: (width_of, formals_of, framed). Value = (separations delta, c5_open
messages of U in order).
P6 key(U) = EMIT, machine, option refs, batch_limit, budget(U), digest(ASC U), requires(U),
frame_facts(U), recursions(U), contract_services(U) at entry, and for each callee: its span,
formals, footprint, windows, live_peak, last_peaks, last_symbolic, contract_services; contents of
listing tables U names. Value = (listing body, span, U's entries in those eight tables, tables
registered, c6_checked delta, K6 result, sum_counter entry/exit/used, helper_port/helper_reads).
Store: one file per (stage, unit, key) under compiler/_scratch/sysc_cache/.
Effect on run F numbers:
 - helpers (2,960 s of P6, 22 min in the one-gadget test) depend on the code, the machine and the
   options only: hit in every later LP24 compile of any program;
 - editing one gadget redoes that unit and the callers whose callee summary changed; unaryQROMSegCoh
   (7,908 s) is redone only when it or a callee summary it reads changes;
 - P1..K5 always run (270 s).
Identity: R1 for P6 (verify mode); C5 is R2.

### P6. Per-unit cache for the listing checkers and for render
K6(U): CHECK, durations, digest(ASC U), digest(listing U), callee footprints, recursive set.
C6 span(U): CHECK, durations, digest(listing U), callee (gformals, gspan, closed form), tables.
L1(helper): CHECK, machine, code digest, digest(listing helper).
L2(U): CHECK, code digest, data_family, extent (program only), synth flag, explicit_maintenance,
digest(.qec U), digest(listing U).
L3: per unit with callee summaries, plus binder_counter handling; simplest first cut is L3 whole.
Render(gadget): EMIT, Canon_service exe digest, digest(gadget), callee formals; the stage folder
already writes one member per gadget.
Value = that unit's counter deltas and message lists; the parent sums and concatenates in unit
order, so the report text is the same.

### P7. Per-unit, per-checker timing lines under SYSC_PROFILE
`timed` around each of K6-again, C6 spans, L1, L2, L3 in `listing_report` and per unit inside C5
(sysc.ml:285) and each checker's unit loop. stderr only. Needed to rank everything above; today
the >3 h block and the 6,947 s block are single numbers.

### Not proposed: parallel P6 units
The unit DAG allows it (helpers are mutually independent), but (i) `sum_counter` numbering is
sequential and the names enter monomial order, so workers cannot reproduce the sequential bytes;
(ii) the critical path is unaryQROMSegCoh alone, 7,908 of 10,678 s, so the best case is 1.3x.
Making sum names per-unit would unlock it but changes emitted bytes once: owner decision.

## 6. Open measurements
- C5 per unit (P7), to know whether the 6,947 s is one unit or spread.
- Each listing checker's time on the run-F dump (replay with P7 timers).
- How many `fresh_sum` names each unit makes (decides how often the sum_counter rule in P5 misses).
- R1: corpus byte-compare with the Sysc_lin tables reset per unit, or verify mode.
- Peak memory of C5 alone and P6 alone from dump A (for P4).
