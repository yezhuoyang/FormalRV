# p6_lookup review (adversarial), 2026-10-03

Read-only. Nothing run except grep / git log / git show. Paths under compiler/lib unless stated.

## What I confirmed in the code

- Timer scope: sysc.ml:391-405. One timed_hook wraps Sysc_schedule.unit_ AND Sysc_keep.k6 (k6_scope + c6_order,
  sysc_keep.ml:599-605). Confirmed.
- prof categories are inclusive and flush is wholly inside "segment placement" (sysc_schedule.ml:1305).
  Untimed in the scheduler: `facts ctx o` per op (1759), barrier `summarize` (1609), with_more_facts/instances
  (1166-1172), merge_exclusive, the recursion closed form (1919-1938, Sysc_lin.equal -> Index_equivalence).
- C6 order per cell: sysc_keep.ml:442-456; `after` 431-434 = lit_diff then context-free Sysc_prove.geq
  (sysc_prove.ml:491-495, fresh `empty ()` memo per call). Confirmed. start and the recorded end are the
  same physical idx for every cell of an access (551, 570-571, add_end 396-398), so a physical-pair key works.
- Commit 5483d6a4 (22:11) names unaryQROMSegCoh as a unit whose two branches were unchecked before it.
  This is direct support for the E -> F growth of the remainder (3,145 s -> 7,149 s).
- Unit shape (unaryQROMSegCoh.qec): arm d>=1 is ~800 straight-line lines, 2 self calls, 212 allocs, 7 magic;
  arm d=0 has loops j < W with table-bit presences. Data addresses are `(rv_database + ...)/1480` and `%1480`:
  quotient atoms, so Sysc_lin.reads_quotient holds for the data forms and every failing provable_ge goes
  through `lemmas` + farkas (sysc_lin.ml:198-211, 452-507).
- The d>=1 arm has no binder in scope, so `instances []` yields nothing: no facts_ne there. `separated`
  then costs 2 geq_by per miss, not the facts_ne fan-out.

## Corrections to the analyst's evidence

1. "Contention factor >= 3.5" is not established by E vs F alone. sysc_schedule.ml was unchanged, but
   sysc_lin.ml (farkas limit, 96220e35 21:38) and sysc_prove.ml changed between E and F. The farkas change can
   only make a run longer, so contention (or paging: heap 8.6 GB, < 1 GB free) is still the likely cause of
   2,647.7 -> 759.0 s, but it is an inference. C (18:54) predates "memo on" (57345d80, 20:03) and
   "C6 in every compile" (dc302bb7, 19:05): C's numbers are not comparable to E/F for code reasons too.
2. "B also applies to the K6/C6 run inside the listing checks": only when the allocated units are kept
   (sysc.ml:377: keep_ir, or SYSC_DUMP_LISTING set, or listing checks off). In a plain compile lasc = []
   and K6/C6 is not re-run (sysc.ml:72-83). In a dump run (run F saved a dump) it IS re-run on every unit,
   i.e. the whole K6+C6 cost is paid twice.
3. Helper units: time / footprint entry is roughly constant (107-188 us per entry over the six LP24 helpers,
   F log 510-557). The untimed helper cost is linear in operations at a fixed 1480 arms, so the log does not
   single out the quadratic `join`; the join costs about 740 list cells copied per access (1480/2), a
   minority of ~150 us per entry.
4. F log: helper lines show "footprint compress" with no enclosing "footprint" category, so line 1954 did not
   run: run F had pack-calls OFF. Proposal F's precondition holds for run F.

## Verdicts

A  SOUND_AND_LIKELY_EFFECTIVE (diagnostic). Cheaper first measurement exists: sysc.ml:83 already prints
   "K6+C6 <unit> <s>" per unit under SYSC_PROFILE=1 when a dump is replayed
   (compiler/test/sysc_listing_replay.ml). The saved F dump gives K6+C6 of unaryQROMSegCoh without a compile.
B  SOUND_AND_LIKELY_EFFECTIVE. Same judgement: `after` is a function of (start, e); a repeated context-free
   geq is idempotent on the atom tables. Corrections: (i) do not hash idx structurally (Hashtbl.hash reads
   ~10 nodes; clocks share prefixes); `check` has one start, so keep an assq list e -> answer per check call,
   or a small table keyed by physical e; (ii) make the `skip` message lazy: lines 452-453 build
   Printf.sprintf with pp (fold start) and pp (fold e) for every cell that is not "Some true", and discard it
   unless SYSC_C6_TRACE=1; (iii) Sysc_prove.splits / controls counters (printed by the replay tool and under
   SYSC_PROVE_CHECK) will drop; they are diagnostics, not listing output.
C  SOUND_BUT_DOUBTFUL_GAIN. Real quadratic, same list, same side effects. Seconds here; a minority share on
   the helpers (see 3).
D  UNSOUND_OR_CHANGES_OUTPUT as written. `poly` of a Sub calls ge0, which under `strong` calls `aux`,
   which is cut off at aux_depth >= 2 (sysc_prove.ml:126-130, 171, 184). `sum_bodies_equal` is a context-free
   `equal` called from inside `poly` (298, 505), possibly inside a nested proof. A polynomial cached at
   aux_depth > 0 can be weaker (a monus atom) than the one computed at depth 0, and would then be reused at
   depth 0. Sound variant: use the shared memo only when not !strong and !aux_depth = 0. Gain after B is small.
E  SOUND_BUT_DOUBTFUL_GAIN. (1),(2),(4) are pure. (3) is sound if the key is (facts_gen, the full `partners`
   table after `scan f; scan facts`), since the lemma set reads f only through it; its side effects
   (prod_atom, div_atoms) are name-keyed and idempotent. Plausible target: the 759 s (failing point-vs-signature
   `separated` queries on quotient forms), but unmeasured.
F  SOUND_BUT_DOUBTFUL_GAIN. Not read when pack-calls is off (1214, 1952-1972 only). Upper bound of the gain
   is the compress time, 1.6-19.2 s per helper, about 60 s of 10,678 s. One more output dependence the analyst
   did not list: op_footprint can `refuse` (733, 738); on a malformed program the refusal text could change.
G  SOUND_BUT_DOUBTFUL_GAIN. At most half of 759 s; large state surface (unit_peaks reset at 1940 between
   passes, live peaks, last_body, c6_segment, win_log).

## Missed

M1 K6+C6 is run twice in a dump/keep_ir compile (P6 hook sysc.ml:403-404 and listing_report sysc.ml:72-83).
   With the unmemoized C6 this alone can account for hours of the "listing checks > 3 h" (inference).
M2 Eager message construction in C6 `check` (sysc_keep.ml:449-453): pp of two clock expressions per cell for
   every unproved comparison. Make it a thunk; same text when traced.
M3 facts_gen is incremented on exit of every fact scope (sysc_lin.ml:216-217), so after any nested loop,
   guard or arm returns, every entry of split_memo, clean_memo, separated_memo, farkas_memo and fact_memo made
   in the enclosing scope is dead although the fact lists are restored to the same physical lists. Restoring
   the saved generation on exit keeps "generation -> fact set" a function and keeps those entries valid.
   Same judgement (a cached value equals its recomputation). Gain unmeasured.
M4 `separated` memo key carries the literal offsets (sysc_lin.ml:343), so a 5278-point magic operation makes
   5278 distinct misses per other signature, each a failing provable_ge that rebuilds the lemma set
   (the forms differ only in the constant). This is the likely content of "segment placement 759 s";
   E(3) addresses the lemma rebuild only.
M5 The ~900 s (contention-adjusted) remainder already present in run E, before C6 entered the arms, is in
   untimed scheduler code or K6 scope and is not addressed by any proposal. Timer A must cover `facts ctx o`
   (1759) and k6_scope.
M6 One compile at a time and enough free memory: not a code change, but the E/F placement ratio says it is
   worth a factor of the order of 3 on the wall clock.

## Measurements still needed

- K6+C6 per unit from the saved dump (replay, SYSC_PROFILE=1): decides hypothesis 2 directly.
- Count of `after` calls that reach Sysc_prove.geq and of those that return false (C6 "not compared").
- Timer A split on a one-gadget input, alone on the machine.
