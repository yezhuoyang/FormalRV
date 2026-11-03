# Per-trip idle windows in the resource VM (idle cadence, rule 3b)

[VM rules](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md) · [Feature closure](../maintenance/FEATURE_CLOSURE_2026-11-01.md)

**Status: installed on the owner's approval ("Approve all", 2 November 2026), as one VM edit with rules 4, 4b and the record case.** As installed it is finer than the rule below and as sound: a program-frame `every` loop whose trips start exactly every period (no charged period, gap base or residue class) gives each data window of a site `data[c + k·v, +len)` (k ≠ 0, c literal) one window per trip, trip j's [f + j·P, l + j·P], in place of the hull, for the idle cadence alone; the qubit checker keeps the hull (`idle_trip_windows`, `idle_replace`; at most 1,000,000 trip windows a loop, past which the hull stays). A step loop keeps the hull. Cases: `ftq_vm/ocaml/test/cases/idle_trips.cases`; `idle_cadence.cases`' `idle_loop_hull_verdict` now counts what its written-out twin counts. It extends rule 3 (the idle cadence) so that Zhou2025 F30 (storage rounds every 8 ms) can be counted at the paper point, whose program frame is one loop over the exponent windows. An edit of `resource_vm.ml` invalidates every stored verdict (owner rule, 2026-10-11).

## The gap it closes

Rule 3 finds a block idle only between the busy intervals of the program frame's actions, and a loop at the program frame is one action whose window holds every use over all its trips (`idle_loop_hull`: 0 idle rounds, against 120 written out, `idle_loop_hull_written`). On Zhou2025 the frame is `zhRecycled`'s loop, so at the paper point only a block's first and last use bound its idle time. The compiler's `root-inline` reaches only the frame's calls, not a loop's trips.

## The rule

For a loop action at the program frame, `for v in [lo, hi) every P` (P the trip period: a literal, or a bounded step with lower bound P⁻ and upper bound P⁺), the VM keeps the loop's body actions with their sites as functions of v, and their offsets in the trip. For each body action a, with its interval [a₀, a₁] in the trip (a₀ already lowered by the action's slack, a₁ its `until`), and each data site of a:

- **Affine site** `data[c + k·v, +len)` with k ≠ 0 and c, k literal: block j is named by the trips v in [v₋(j), v₊(j)], the solution of `j·bq < c + k·v + len` and `c + k·v < (j + 1)·bq` with v in [lo, hi). The block is busy over the hull of those trips' intervals: [L + v₋·P⁻ + a₀, L + v₊·P⁺ + a₁], L the loop's start. One interval per (action, block): O(blocks × actions) work, independent of the trip count.
- **Site constant in v** (k = 0): busy over [L + lo·P⁻ + a₀, L + (hi − 1)·P⁺ + a₁], the loop's hull, as today.
- **Any other site** (a table, a nonlinear term, a symbolic coefficient or bound): every block it may name is busy over the loop's hull, as today.
- **A body action that is itself a loop, call, guard or case**: its own window, as rule 3 takes it at the frame (a nested loop's trips are not split; a guard counts as taken, a `case` joins its arms).

The stretch rule is unchanged: gaps between a block's busy intervals and the run's ends, n = ⌊s/R⌋ − 2 removed active rounds, ⌈n·R/P_idle⌉ idle rounds.

## Why it is sound

- **Every use is inside an interval.** Trip v of a loop with period at least P⁻ and at most P⁺ starts in [L + v·P⁻, L + v·P⁺] (the VM's own trip timing; a bounded step's late region is already lowered by its slack, as rule 3 relies on). A body action of that trip uses its sites within [start + a₀, start + a₁]. For the affine case the trips that name block j are exactly v₋..v₊ (the inequalities are the site's address range against the block's), so the hull over them holds every use of block j by that action. Every other case keeps today's interval.
- **The qubit checker reads the same actions.** The body actions are the ones the checker places per trip, so a use the intervals miss would also be one the checker misses.
- **The counts keep rule 3's properties.** Intervals only shrink against today's loop hull, and each is still a superset of the uses it stands for, so the monotone active count, the monotone total and coverage hold per stretch, as stated for rule 3. A finer view (the loop written out) never reports fewer active rounds or rounds in all than the loop form under this rule.
- **The trust boundary is unchanged.** Blocks are data[j·bq, (j + 1)·bq), and the storage cadence and ε_idle are the paper's premise.

## What it would measure

Zhou2025 at the paper point: the storage rounds of a block idle across the loop's trips, for instance a factor-register window not read during another window's lookup-addition. Under the paper's own premise ε_idle ≥ 1.73·10⁻¹⁴, `zh_idle_not_cheaper` already shows the success bound cannot rise. The rule would give the paper's syndrome-round count, which no runtime or success figure prices.

## Draft cases

`ftq_vm/ocaml/test/cases/idle_trips.cases`: the affine loop against its written-out twin, a constant site, a quotient site walked by residue classes (kept hulls: 100 idle rounds against the written-out 120, never more), two trips a block, a guarded body, a step loop (hull), a negative coefficient and the loop inside a call (hull).

## After the first independent review (2 November 2026)

A window's trips go with the window at the same place of the loop's window list, and only when that list is, window by window, the one they were made for; two windows with the same hull (the arms of a `case` over trips naming blocks k and 3 - k) had taken one list for both (`review_r5.cases`, `rv_idle_trips_by_place`: 8 stretches, as written out, against 6).
