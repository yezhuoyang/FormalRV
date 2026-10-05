# qec_sys_staged speed plan for CainXu2026 (planner, 2026-10-03)

Read-only study: nothing was run or edited. Sources are the five analyst notes and five reviews in this folder. Line numbers are the working tree's and may be off by 4-5 in `sysc.ml` and `sysc_keep.ml`, which the owner is editing. The profile log is now named `staged_compile_f_stopped_in_listing_checks.stderr.log`.

## 1. Bottom line

- **A checker or prover change can be tested without a compile today.** Replay run F's saved listing with `compiler/test/sysc_listing_replay.ml`. It is slow only because of one pass (the K6 + C6 dependence re-run), which steps 2-3 below fix and step 5 lets you skip.
- **Three small edits in `sysc_keep.ml` target most of the measured time**: about 6,000 s of P6 and most of the 3 h+ listing stall. This is inferred from code and run-to-run differences, not measured.
- **Under 1 hour for the full compile is plausible but not shown.** Three blocks have no measurement yet: C5 per unit (6,947 s), about 3,000 s of `unaryQROMSegCoh` that no timer covers, and L3, which has never finished on the full program.
- **Run one compile at a time.** Runs C, E and F overlapped; the same code took 2,648 s and 759 s for the same segment placement. Every wall number in the profile carries this.

## 2. Where the time goes

| Block | Run F | What is known |
|---|---|---|
| P1 to K5 | 270 s | PROFILE |
| C5 allocation check | 6,947 s | PROFILE total only; no per-unit line, no prover counter |
| P6 `unaryQROMSegCoh` | 7,908 s | PROFILE: 759 s segment placement, 7,149 s in no category. The timer also wraps K6 + C6 order (`sysc.ml:391-405`) |
| P6 ten LP24 helpers | 2,720 s | PROFILE: 143 s in scheduler categories. Run C (no C6 order in P6) left 29-73 s per helper outside them, run F 117-711 s |
| P6 other units, P7 scope | 90 s | PROFILE |
| Listing checks, dump run | over 11,644 s, unfinished | Only F kept the allocated units, so only F re-ran K6 + C6 on every unit (`sysc.ml:72-83`, `377`) |
| Listing checks, plain run | 730 s (C, to L2), 2,599 s (E, spans only) | PROFILE by wall arithmetic; L3 never reached |

## 3. Step 0: no code change, do today

1. One compile at a time, with memory free (heaps reach 6.5-10 GB).
2. Iteration runs: `SYSC_C5=off` removes 6,947 s. C5 is report-only. Caveat: C5 registers atoms in `Sysc_lin` tables that P6 reads, so the `.sysprog` of a C5-off run is not proved byte-equal to a default run. The install compile keeps C5 on.
3. Experiment E0 (decides several items below): compile the 66-example corpus and GE2021 with `SYSC_C5=off` and with the default, and `cmp` the `.sysprog`. Equal output is evidence that checker history does not reach the emitter.
4. When the machine is free, replay the F dump alone with `SYSC_PROFILE=1`. The tree already prints `K6+C6 <unit>` (`sysc.ml:79-83`) and per-unit C6 spans (`sysc_keep.ml:1337-1342`). This measures the largest inferred hot spot with no compile.

## 4. Timers to add first (rank 1, effort S, stderr only under SYSC_PROFILE)

No output or verdict changes. The counters must not call `Sysc_lin.poly`, `ck` or `pp` on anything the code does not already key, or they shift the global atom tables.

| Where | Timer or counter | Decides |
|---|---|---|
| `sysc.ml:402-404` | separate `Sysc_schedule.unit_`, `k6_scope`, `c6_order` per unit | whether the 7,149 s and the helper remainder are C6 order |
| `sysc_keep.ml` `c6_order` | cells checked, `after` calls, `lit_diff` answers, `Sysc_prove.geq` calls and seconds, `extent` seconds | ranks 2 and 3 |
| `sysc.ml:289` C5 | per-unit wall; `le` calls by outcome and winning attempt; splits per `le`; LP count and time; attempt-3 time; join time (`sysc_keep.ml:947`) | all C5 items |
| `sysc.ml` `listing_report` | one total each for L1, L2, L3; L3 per unit; prover calls per caller | L3 has never been timed |
| `sysc_schedule.ml` | `facts ctx o` (1759), barrier `summarize` (1609), `with_more_facts` (1166), recursion closed form (1919-1938); inside `flush`: accesses, ready, route_bound, place, late move, emit | the 3,000 s present before C6 entered the arms |
| `sysc_lin.ml` | `provable_ge`, `two_facts`, `lemmas`, `farkas` calls and seconds; hits and misses of `separated_memo`, `split_memo`, `farkas_memo` | the 759 s segment placement |
| P7 render | `count_file`, `gadget_body_for_export`, canon service misses and pipe time | the 315 s render |
| C4 (`sysc_check.ml`), P2 `need_helper` | per-unit time | small items |

## 5. Ranked plan

"Same judgement" means the check proves exactly what it proves today; "byte-identical" refers to the `.sysprog`. Tests are defined in section 8.

| Rank | Id (analyst) | Change | Stage and seconds targeted | Effort | Files | Identical? | Cheapest test |
|---|---|---|---|---|---|---|---|
| 1 | Timers (c5.P0, lookup.A, helpers.H7, listing.A, inc.I7) | Section 4 | none; turns every figure below into a measurement | S | `sysc.ml`, `sysc_keep.ml`, `sysc_schedule.ml`, `sysc_lin.ml` | Output unchanged (stderr only) | T-corpus |
| 2 | lookup.B = listing.F(2), plus lazy messages | In `check` (`sysc_keep.ml:442-456`) keep one answer per physical end for the single start (assq list per `check` call), so `after` runs once per distinct pair, not once per cell. Pass the `skip` and `c6_open` text as a thunk (449-453). Cache `lit_diff` per pair. Counters still increment per cell | about 4,000 s of `unaryQROMSegCoh` P6 (F minus E, inferred) and the same pass in a dump or replay run | S | `sysc_keep.ml` | Same judgement: `after` depends only on its two arguments; a repeated context-free `geq` writes the same atoms. Diagnostic split counters drop | T-replay, T-corpus |
| 3 | helpers.H1 = listing.F(1) = lookup.C | `extent` (`sysc_keep.ml:468-518`): visit every child in order, concatenate once, instead of `x @ y` in a left fold (471-473, 488, 498). Must not stop at the first `None` | 1,800-2,200 s of helper P6 (2,720 s to 500-900 s), and the same again per replay | S | `sysc_keep.ml` | Same judgement: same list, same order, same side effects (`not_compared`, footprints, atom registration) | T-replay on helpers, T-corpus |
| 4 | helpers.H2, reviewer's variant | When units are kept only because of `SYSC_DUMP_LISTING`, marshal `checked` with `lasc` as today but call the in-process `listing_report` with `lasc = []`. Leave P6 alone | the whole dump-only re-run: over 3 h in run F, a few hundred seconds after ranks 2-3 | S | `sysc.ml` | A dump compile then performs exactly the checks of a plain compile. The report loses the "C6 dependences (within scopes)" line a dump run prints today. Owner decision: today's dump run checks call footprints, which a plain compile never does | T-corpus with and without dump |
| 5 | inc.I8 | Replay selectors: filter `lasc` by unit (or none), select spans, L1, L2, L3. A selected run prints "partial" and exits non-zero | development loop only | S | `compiler/test/sysc_listing_replay.ml`, `sysc.ml` | Tool only; accepting verdict still comes from a full check | run on the F dump |
| 6 | c5.P2 with reviewer's limits, plus two missed hoists | (a) Memo `ge0` on (interned fact chain, polynomial key), only with strong off, never storing a `false` that came from an exception; share the per-context `poly` memo by the same id. (b) Hoist `at next s` and `at next ps` out of the pair loops (`sysc_keep.ml:896-897`, 903-904). (c) Cache attempt 3's context per (scope, shift set, added facts) (801-830) | C5, 6,947 s. Gain unmeasured; rank within C5 after the counters | M | `sysc_prove.ml`, `sysc_keep.ml` | Same judgement: `ge0` reads only the fact list, the polynomial and never-reset name-keyed tables | T-c5, T-corpus |
| 7 | c5.P6 with lazy presence keys | Linear dedup and join at `sysc_keep.ml:947` only; bucket by address key, compare presence keys inside a bucket | C5: seconds to tens of seconds per large unit | S | `sysc_keep.ml` | Same list. Eager presence keys would shift atom numbering, hence the lazy form | T-c5, T-corpus |
| 8 | listing.C | Before a context-free prover call, compare the two `Sysc_lin.exact` forms: equal terms with different constants answer `false` at once. Skip when `Sysc_lin.has_facts ()` | L3 band matching and K6 batch matching; L3 is unmeasured and may be the largest listing check | S | `sysc_prove.ml` or the callers in `sysc_keep.ml:32`, `sysc_listing.ml:650-653, 688, 713` | Same answer for each call, but skipped calls skip atom registrations, so a later verdict could differ where the prover is incomplete | T-replay report diff |
| 9 | listing.D part 2 only | Cache canon keys per band; drop the second `proved_at` pass that repeats a proof `starts_at` just failed (`sysc_listing.ml:689-708`) | about half of `next_read` prover calls | S | `sysc_listing.ml` | Same judgement; match order unchanged | T-replay |
| 10 | listing.B = lookup.D, keyed | Shared root memo for the empty context, keyed by (strong, aux_depth) or bypassed when strong is set or aux_depth > 0 | calls that end at the root; small after ranks 2 and 8 | S | `sysc_prove.ml` | Same judgement only with that key; bound the memo's size | T-replay |
| 11 | lookup.E, lookup M3, lookup M4 | Lemma-set cache keyed by generation plus the partners table; restore `facts_gen` on scope exit (`sysc_lin.ml:216-217`); address the per-constant misses of `separated_memo` (`sysc_lin.ml:343`) | segment placement 759 s and part of the unattributed 3,000 s; needs the rank-1 timers | M | `sysc_lin.ml` | Same judgement if a cached value equals its recomputation; check with a recompute-and-compare run | T-initg, T-corpus |
| 12 | c5.P1, c5.P3, c5.P7(a-c) | Negative-monomial filter before the simplex; skip the repeated third attempt (strong off only); leaner tableau with the iteration limit computed from the original row count | C5 and every `ge0`; do only if counters show LP time matters | S-M | `sysc_prove.ml`, `sysc_lin.ml`, `sysc_keep.ml` | Same judgement | T-c5 |
| 13 | helpers.H4, helpers.H3 = lookup.F, listing.I, helpers.H5, helpers.H6(a) | C4 route set (keep the list for `kill`); no window log when pack-calls is off; L1 route map with a dead-route flag; one K6 key per operation; memo `factor_row` | about 60 s, 56 s, 1-2 min, unknown, seconds | S | `sysc_check.ml`, `sysc_schedule.ml`, `sysc_listing.ml`, `sysc_keep.ml`, `sysc_expand.ml` | H4 same predicate; H3 needs the corpus byte-compare; others same judgement | T-corpus |
| 14 | listing.J | Memo in front of the canon service, after render's parts are timed | render, 315 s on the one-gadget input; gain unverified | S | `sys_ast.ml`, `canon_service.ml` | Byte-identical only if shown | T-initg `cmp` |
| 15 | inc.I1 + inc.I3 + inc.I5, corrected | Dump header, dump after K5 with `--from-dump`, per-unit P6 cache. Key must include the checker digest for K6, the binder tables (`independent_binders`, `family_binders`), `tight_division`, `decoder_bw_bound` and the environment switches. Verify mode mandatory | redo only changed units; helpers hit across LP24 compiles | L | `sysc.ml`, `sysc_schedule.ml`, `bin/qec_sys_staged.ml` | Not shown: a hit skips the unit's `Sysc_lin` registrations. Needs E0 and a per-unit table reset with one corpus re-baseline | verify mode on corpus |

### Dropped or held

- **Dropped as changing output or the report**: c5.P10 (stronger prover, owner matter), listing.D part 1 (changes match order), helpers.H2 as written, listing.B and lookup.D as written, listing.K for L3, inc.I5 as specified (key lacked the checker).
- **Dropped as not worth it**: c5.P5 (about 21k cheap pairs), lookup.G (at most 380 s, large state), helpers.H9 (55 s), helpers.H6(b), listing.G (literal path already trivial), listing.E (rank 4 covers it).
- **Held until measured**: c5.P4 and c5.P9 (may be slower; P4 rests on prover soundness), listing.H (bucket lengths unknown), c5.P8, helpers.H8, inc.I6 (no hit after a compiler rebuild, which is the current mode), inc.I4 (needs about 17 GB free; changes P6's table history like C5-off).
- **inc.I2 (install from the replay, no final compile)**: byte identity is not implied, because checkers write tables the emitter reads. Usable only as: install from the replay, run one straight compile with the final compiler off the critical path, `cmp`.

## 6. Dependencies

- Rank 1 before 6-14: their gains are estimates until the counters exist. Ranks 2-5 do not need it; the code-level defect is confirmed in each.
- Ranks 2 and 3 touch the same function group in `sysc_keep.ml`; land them together and test once.
- Rank 4 is worth little before 2-3 only in the sense that 2-3 shrink what it removes; it is still the cheapest way to get a dump without the stall.
- Rank 10 is small once 2 and 8 are in. Rank 12 is small once 6 is in.
- Rank 15 depends on E0 and on ranks 2-3 (after them the helper prize is 500-900 s).
- `sysc.ml` and `sysc_keep.ml` have uncommitted owner edits: coordinate, do not overwrite.

## 7. Fastest path to a working cycle

**(a) Checker or prover change tested in seconds to minutes**
1. Today: replay the F dump with `SYSC_REPLAY_SPANS=<unit>` for span items. For other checks the replay first runs the slow K6 + C6 pass.
2. Land ranks 2, 3 and 5. Then a replay of one unit's spans, L2 or L3 is seconds to minutes, and a full replay is bounded by spans + L1 + L2 + L3 (17-45 min in runs C and E, L3 unknown).
3. For C5: `SYSC_C5_UNITS=<unit>` exists; it still needs P1-K5 (270 s).

**(b) One gadget recompiled in minutes**
1. Today: a one-gadget LP24 input, as done for `qclaInitG` (about 28 min, of which about 22 min is helper P6).
2. After ranks 2-3: helper P6 falls to roughly 8-15 min on that input (estimate from the 500-900 s figure).
3. Getting below that needs the helper cache (rank 15) or more helper work found by the timers. A one-gadget run is a development test; the installed artifact still comes from a full compile.

**(c) Full compile under 1 hour**

| After | Expected plain-compile time | Basis |
|---|---|---|
| Today, alone on the machine | about 5-6 h | 270 + 6,947 + 10,678 + 41 + listing 2,600-3,600 + L3 unknown |
| Ranks 2-4 | about 3.5-4.5 h | P6 falls by about 6,000 s (inferred) |
| + C5 work (rank 6-7) | 2-2.5 h if C5 falls to minutes | unmeasured; depends on the counters |
| + ranks 8-11 | under 1 h only if the 3,000 s remainder, the span check (2,599 s in E) and L3 all fall | not established |

The span check's cost is in failing ends (1,217 in run E); it shrinks as the owner's prover fixes land, not through this plan.

## 8. Tests

- **T-corpus**: 66-example corpus plus GE2021, old binary against new, `cmp` every `.sysprog` and diff the report text. Required for every change that adds, removes or reorders `Sysc_lin.poly` or `canon_key` calls.
- **T-replay**: replay a saved dump with old and new checker code, diff the report. Use an `initg` dump for speed, the F dump for coverage.
- **T-c5**: `SYSC_C5_UNITS=unaryQROMSegCoh` (then `powerProduct`), diff the `[c5]` lines and the open-item count (239 on the full program).
- **T-initg**: one-gadget LP24 compile, `cmp` against a baseline made with the current binary. The existing `scratchpad/diag/initg.sysprog` (190,704,973 bytes) came from an older binary, so make a fresh baseline first.
- **Final**: one full compile alone, with C5 on, for the installed artifact.

## 9. Not established

- Which unit or attempt holds C5's 6,947 s. The analyst's failing-search model is contradicted by the short-circuit at `sysc_prove.ml:389`.
- The 3,000 s of `unaryQROMSegCoh` present in runs C and E before C6 entered the arms.
- L3's cost on the full program.
- Whether checker history ever changes an emitted byte (E0).
- The contention factor; only a compile alone on the machine gives usable absolute numbers.
