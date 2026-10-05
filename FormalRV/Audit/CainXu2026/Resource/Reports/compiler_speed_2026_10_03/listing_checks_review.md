# listing_checks: adversarial review of proposals A-K

Read-only review, 2026-10-03 09:00-09:25. Nothing was run except grep on logs. Paths are under
`compiler/lib` unless stated. The log named `staged_compile_f.stderr.log` is now
`staged_compile_f_stopped_in_listing_checks.stderr.log`. `replay_g.*.log` were still empty at 09:01.

## What I confirmed from logs

- C: wall 17,872 s, stage timers 17,142 s, so 730 s in listing_report (refused at L2). No dump.
- E: wall 18,935 s, 2,599 s in listing_report, refused in C6 spans. No dump (run_full_e.sh has no SYSC_DUMP_LISTING).
- F: dump on, 11,644 s in listing_report at stop, no output. F's binary has no K6+C6 timer.
- initg (one gadget, older binary, report has no C6 lines at all): `L1, L2 listing 950.35 s` is L1 + L2 + L3 only.
  qclaInitG itself took 1.9 s in P6. So L3 on one authored unit may be hundreds of seconds.
- L3 has never run to completion on the full program in any run (C stopped at L2, E at spans, F stopped).
  Its full-program cost is unknown and may be the largest item.
- Helper P6 remainders (unit timer minus scheduler sub-timers) scale with E*k/2 at a constant ~100 MB/s
  (p6_helpers_notes.md table). That is good circumstantial evidence for the quadratic `x @ y` in `extent`.
- Runs overlapped (C, E, F) and free memory is under 1 GB; heap was 9.9 GB at entry to F's listing checks.
  All wall numbers carry contention and possibly paging.

## Verdicts

| id | verdict | main reason |
|---|---|---|
| A | sound, do first | stderr only; needed because every ranking below is inferred |
| B | changes verdicts as written | `poly` depends on `Sysc_prove.strong` (ge0 at sysc_prove.ml:140, used in the Sub case 242-243); `holds` (sysc_keep.ml:1050, 1331, 790, 833) retries the same call with strong on. A shared root memo would hand the plain polynomial to the strong retry. Fix: key the root memo by (strong, aux_depth) or bypass it when strong. Also gains little on failing calls: the cost is in the split tree, where `extend` (70) still makes fresh memos |
| C | sound, likely effective | exact forms with equal terms and different constants differ at every valuation; only `false` is short-circuited. Must be skipped under `Sysc_lin.has_facts ()`. Cannot call Sysc_listing.lit_diff from Sysc_prove (dependency order): use Sysc_lin.exact |
| D | part (1) changes match order | next_read returns the first unused read in array order that matches by key OR by starts_at. "Exact-key hits first" can return a later read than today. And in a failing scan the table saves nothing. Keep: cached canon keys and dropping the second pass |
| E | sound, small gain after F | must also record a `Changed` raised at P6 time (SYSC_KEEP_REPORT=1 turns it into a stderr line there, but listing_report refuses). Does not skip c6_order for units with calls, which is where unaryQROMSegCoh's time is thought to be |
| F | sound, likely effective | (1) must not short-circuit on None: `extent` bumps `rep.not_compared` (425) and fills footprints. (2) should also make the skip/violation messages lazy (see missed 1) |
| G | sound, doubtful gain | literal ends are already trivial (Sysc_lin.geq at 1242 for c0; in an arm `nonneg` on a constant). One getenv per end, not three. Failing ends keep full cost. (2) reorders prover calls |
| H | sound, doubtful gain | bucket lengths unmeasured |
| I | sound, doubtful gain | tens of seconds. Needs a dead-route flag, not only removal of the named qubits |
| J | sound for the memo, gain unverifiable | 9 M x (enc + tokenize + dec) is tens of seconds, not 315 s. The literal table saves no pipe trips unless identity of the normaliser on literals is assumed |
| K | L3 part unsafe as written | L3 summaries carry binder names from a global counter (sysc_listing.ml:646-647). A cached summary reused in a process whose counter restarts can collide with fresh names |

## Hot spots the analyst missed or under-weighted

1. sysc_keep.ml:449-453 and 443: the message passed to `skip` is built eagerly (`Printf.sprintf ... (pp (fold start)) (pp (fold e))`)
   for every not-compared cell, traced or not; 437 reads the environment per skip. With a 5,278-cell patch and
   symbolic times this is one large print per cell. The `after` memo of F(2) does not remove it.
2. sysc_listing.ml:27-29 `lit_diff` sorts both term lists on every call. Atom names are printed expressions
   (hundreds of characters with long common prefixes). Called per cell per end in `add_end` (397-398) and `after` (432).
3. Failing prover calls: the cost is the split tree (sysc_prove.ml:383-389, depth 8, fresh memo per `extend`),
   not the root normalization. Only C (and fewer calls) reduces it.
4. listing_report has no per-unit memo reset (the P6 hook has: sysc.ml:396-400). Fold memo, exact_memo, poly_memo
   grow across 4 M operations on a 9.9 GB heap with under 1 GB free.
5. L1 walk_line: `kill` (102) is quadratic in routes for the round helpers (3,822 routes: 7.3 M route pairs x 121 string
   compares each), and line 146 scans all live routes for the round helpers and the encoder too, not only ladders.
6. L3 `attempt` (sysc_listing.ml:967-972) runs a unit's whole matching twice when it does not close.
7. Sysc_prove.Phys and Sysc_lin.Phys hash with Hashtbl.hash (10 meaningful words) and compare by `==`:
   the analyst lists this (item 13) but proposes nothing outside B.

## Order I would do them

A (replay alone on the machine) -> F(1) -> F(2) with lazy messages -> C -> D without the reordering -> B with the strong key.
E only if K6 is still slow after F. G, H, I, J after measurement. K not for L3 until the binder counter is handled.
