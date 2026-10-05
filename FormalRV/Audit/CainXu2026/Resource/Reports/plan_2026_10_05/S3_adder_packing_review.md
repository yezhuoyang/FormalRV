# Review of S3_adder_packing (QCLA level-loop clocks): read-only, 2026-10-05

Verdict: NEEDS_CHANGES. The diagnosis, the numbers and the core rules are right. The pass placement is wrong, the
guard claims for presence-split are overstated, part (D) needs a stated side condition, and the effort is low.

## Checked and confirmed
- `clockable` (sysc_schedule.ml:1147) returns false for `Pow` and for a `Div` whose divisor mentions v. `loop_at`
  (:1892-2052) then takes `period_l = bound_over (span_bound span)` (:1918, :2051). The listing shows
  `qclaPRounds ... every 7030869000*(n/2 - 1)`, and the inverses use `every 7030869000*(n - 1)` / `*n` over a
  `case 1 - (1 - (lg - ...))` (listing gadget headers near L3888375-3888399).
- A `case` span is the `wmax` of its arms (:2228), and `span_bound` rewrites presences to 1 (:632). Presence-weighted
  spans exist only for recursion ranks (:2223-2227).
- The model (`S3_adder_packing_model.py`, re-run) gives 928,798.454 s declared (equal to the listing), 159,016.731 s
  exact (x5.841), 159,579.201 s proposed (+0.354 %), and 64,133,806 d -> 59,623,404 d (-7.03 %).
- Report error confirmed. runtime_at_paper_point.txt gives 5,541,160,853,073,787,024,000 ns = 5.541e12 s, but the report
  says "5.541×10¹⁸ s" (§1 item 2, §4.2 heading).
- `Sys_ast.declared_step` (sys_ast.ml) makes any period that holds a Σ a step. So the closed-form, Σ-free total is
  the right choice for keeping the k < 418 and m < 606 ancestors on `every`.
- C6 spans refuses when it has open items (sysc.ml:87-91; it only reports under `SYSC_LISTING_REPORT_ONLY`). The
  CainXu compile had 0 open items (`final_compile_run3.report.txt` :65). The fit check is real (sysc_keep.ml:2136-2289).
- The Lean files exist: ProverFacts.lean (`presence`, `monus_cases`, `presence_count`, floor/pow facts) and Spans.lean
  (`.clocked`, `bound = Σ step`, `clock_prefix`, `ends_le_bound`, `within_span`).
- The telescoping algebra holds for both directions of E, including E = 0 at the ends:
  (2A)/2^(e+1) = A/2^e exactly, ceil(m/2) = m - m/2, and F2 is a majorant of at most +1.
- No `.prog` edit, no language change and no VM change. Both passes are general and off by default.
  `regenerate_paper_listings.py` has CainXu at GE_OPTS + adaptive-pitch, independent-trips (22a8342d), as stated.

## Problems
1. **The pass placement contradicts itself.** The design says to apply presence-split "where peel-first is applied
   (sysc.ml:336/392/773)" and also "after unroll-small has substituted the one-trip s binder". peel-first runs
   before unroll-small at all three sites (336/337, 392/397, 773/774). In the `.qec` the presence is
   `for 0 <= rv_g1 < 1 - (1 - s)` inside the one-trip loop `for lg-1-rv_d0 <= s < lg-1-rv_d0+1` (qclaPRoundsInv).
   So the selector is affine in rv_d0 only after unroll-small runs. Place presence-split after unroll-small at
   :337, :397-400 and :774, and run `unroll_small`/`monus_bounds` again on the pieces. The leftover piece is
   `For(v, lg-1, lg, skip)`, a one-trip skip loop that monus_bounds does not drop.
2. **The claimed guards do not cover presence-split.**
   - C2 checks templates before the optional passes.
   - K4 compares the post-opt `units` against the P4 output (sysc.ml:415-416), so K4-K6 never see the pass's
     own change.
   - The L2 census refuses only a shortfall. Listing > demand goes to `more` without refusal
     (sysc_listing.ml:749-750).

   So if a piece were wrongly decided as present, the program would gain an extra `qclaPLevel` call at s = 0. That
   violates the callee's `requires 1 ≤ s`, and no listed checker refuses it. The design's mutant "off-by-one
   breakpoint ... caught by the L2 census" works only in the dropping direction. The real guard is the in-pass
   Farkas certificate.

   Fix it in one of two ways:
   - (a) a Lean lemma for the split rule (range append, with presences decided only by Certificate-checked facts),
     with the pass refusing when a certificate does not check; or
   - (b) a translation check before and after the opt: the census of the pre-opt unit equals that of the post-opt
     unit exactly, and refusal on any difference.

   Also state this explicitly as the "verified by" clause. peel-first and unroll-small have the same gap today;
   that is a precedent, not a justification.
3. **Part (D) needs a side condition.** C6 spans proves each trip end <= `base + step`, where `base` is the first
   item's start (`first_start`, sysc_keep.ml:2145-2154). That is sound for spans ("any B being sound"). It
   proves the trips are serial only if every operation of a trip starts at or after `base`, for example base = 0
   or base = the minimum start. Otherwise trip k may end after trip k+1 starts.

   (D) is also not optional. A step loop is counted "not compared" with no seriality check at all
   (sysc_keep.ml:933, and `uncompared`/`sequential_loop` is not called). So moving the six level loops to `step`
   removes them from C6 trips, and they carry real dependences (level s reads level s-1). (D) must:
   - reuse fits proved with base <= the minimum start (here the body is one call at @0, so this holds); and
   - otherwise fall back to `uncompared` with `sequential_loop`, not a silent count.
4. **Precedence over pipelining and independent trips.** `clocked` is decided before `piped`/`indep`
   (:1921, :1931). Turning on dyadic-clocks therefore disables pipeline-loops, adaptive-pitch and
   independent-trips for every loop of dyadic form. That includes loops that may get a better schedule today, such
   as powerProduct. Either make dyadic-clocks the fallback in the `None ->` branch only (when piped = None and
   indep = None), or add a check in T4 that no loop that is pipelined or independent today becomes clocked.
5. **The prover work is underestimated.**
   - `Div(a, b)` with a non-literal divisor is an opaque atom keyed by the polynomials of a and b
     (sysc_prove.ml:296). F1 needs a new canonicalization of `A/2^(e+1)` onto `(A/2^e)/2`.
   - F2 needs a relation between two atoms injected as a fact.
   - F3 telescoping in the Sum arm (:306) must match a summand `f(w+1) -. f(w)` whose monus is exact by
     monotonicity under the sum's binder range.

   Budget 2-3 d for F1-F3 plus the Lean mirrors, not 1 d. The total is about 6-8 d, not 4-5 d.
6. **T4's "L2 census equal" may fail for a harmless reason.** After the split, calls that ran under a `case` arm
   (guard depth 1) run unguarded. The `.qec` demand comes from presence loops. Rows can move from `exact` to
   `more` without anything being wrong. Specify the expectation as: unproved = 0, and every `more` row is
   explained, with no new `more` row for qclaPLevel/qclaGLevel. Better still, rely on the check in 2(b).
7. **The "after S1 + S2: 1.170 M d" figure depends on order.** It subtracts the absolute S3 slack at today's
   Toffoli slot T = 7.03 s. If S1 or S4 shortens the qclaPLevel trip, S3's absolute saving shrinks in proportion to
   the new T. The ratios (x5.82 on the adder, 7.03 % of today's program) are the robust claims.
8. **Minor points.**
   - The breakpoint is computed from `lg - (rv_d0 + 1)`, a monus. Recognize it as `(lg-1) - v` only where the range
     facts make it exact. A wrong b only leaves the presence undecided, so this is safe.
   - The model comment says "peel-last". The pass is presence-split; keep the names consistent.
   - The `qclaPLevel` span is `c*(n/2^s - 1)`, a monus with a constant. The rule "drop a negative constant under a
     monus" must apply only to a constant subtracted at the top of the atom's monus, never inside A or E.

## Owner rules
- General passes, off by default, with no `.prog` change: OK.
- No reduction or pruning of work: OK. Only zero-trip presence loops disappear.
- Verified passes: dyadic-clocks is guarded by refusing checkers (C6 spans fits and totals, with Lean
  Spans/ProverFacts). presence-split is NOT guarded as claimed; see problem 2.
- The VM per-trip walk of at most 12 trips against the 09-28 "sums, not per trip, even in the VM" rule is
  correctly flagged for the owner.
- The opt-set change for CainXu needs owner approval, and the design says so.

## Effect
Realistic. At the paper point: adder 928,798 s -> 159,579 s (x5.82), program -4.51 M d (-7.03 %). Both parts are needed;
with clocks only, the adder is about 203-218 k s.
