# S3: QCLA level loops at their longest trip — design notes (read-only investigation, 2026-10-05)

Model script: `S3_adder_packing_model.py` (same folder). It reproduces the listing's declared adder exactly
(928,798.454 s) and the report's per-level figure (159,016.7 s).

## 1. Where the slack comes from (COMPILED; listing + compiler source)

The `.prog` level loops (`qclaPRounds`, `qclaGRounds`, `qclaCRounds` and the `...Inv` variants) call a level gadget whose
trip count is dyadic: `qclaPLevel` spans `7030869000*(n/2^s - 1)`, `qclaGLevel` `...*(n/2^s)`, `qclaCLevel`
`...*((n/2^s + 1)/2 - 1)`. The caller's loop is emitted as `every <max over s>`:

- `qclaPRounds`: `for 1 <= s < lg every 7030869000*(n/2 - 1)` (the s = 1 trip for every s).
- `qclaPRoundsInv` / `qclaGRoundsInv`: `for 0 <= rv_d0 < lg[+1] every 7030869000*(n - 1)` / `*n`, i.e. the s = 0 level,
  which the `case 1 - (1 - (lg - ...))` arm 0 (`skip`) never runs.

Why `trip-clocks` (on in GE_OPTS, so on for CainXu) did not fire: `Sysc_schedule.clockable`
(`compiler/lib/qec_to_sys/sysc_schedule.ml:1147`) rejects the binder inside `Pow` and inside a divisor
(`n / 2^s`), because the VM's Symsum algebra has no closed form for it. The loop then falls to
`period_l = Sysc_alloc.bound_over v (span_bound span)` (`:1918`, `:2051`), i.e. the widest trip.
Second cause (inverse loops): the `Cases` span is `wmax` of the arms (`:2228`) and `span_bound` sets every presence
to 1 (`:631`), so even a clocked trip would charge s = 0 at arm 1's span `c*(n-1)`.

## 2. Numbers at the point (n = 2086, carry tree N = 2085, LG = 11; Toffoli slot 7.030869 s)

| loop | declared trips | exact | telescoped (proposal) |
|---|---:|---:|---:|
| P rounds | 10,410 | 2,070 | 2,083 |
| G rounds | 11,462 | 2,081 | 2,084 |
| C rounds | 11,462 | 2,073 | 2,084 |
| P inverse | 22,924 | 2,070 | 2,083 |
| C inverse | 11,462 | 2,073 | 2,084 |
| G inverse | 25,020 | 2,081 | 2,084 |

Adder: declared 928,798.5 s; exact per level 159,016.7 s (×5.84); proposal 159,579.2 s (×5.82, +0.35 %).
Without the inverse-loop fix (clocks only): about 203,000–218,000 s (×4.3–4.6).
Program: 64,133,806 d → 59,623,404 d (×1.076, −7.03 %). After S1 + S2 (report: 5.68 M d) → 1.170 M d (×4.86;
the report's ×4.87 assumed exact per-level clocks).

## 3. Design

A. `presence-split` (new R2 optional pass, `sysc_opt.ml`, beside `peel_first`; selected in `sysc.ml` where
   `peel-first` is applied, l. 336/392/773). For `For(v, lo, hi, B)` whose body (after `unroll-small` substituted the
   one-trip `s` binder) holds a presence `1 -. (1 -. x)` with `x = a -. v` or `x = v + a` (unit coefficient, `a` free of v),
   take the breakpoint b (`a` or `1 -. a`). When the unit facts plus the loop range prove `lo <= b <= hi`, emit
   `For(v, lo, b, B[presence := 1]) ; For(v, b, hi, B[presence := 0])`. Each piece's presences are decided by
   `Sysc_lin` under that piece's range facts. Empty loops are then dropped by `monus_bounds`, and groups are renamed in
   one copy as `peel_first` does. Index values are unchanged, so addresses, frames and C5 are unchanged.
   Sound: loop splitting is an identity with the trips in the same order. A presence is replaced only where a Farkas
   certificate proves its value (Lean `ProverFacts.presence`). The only work removed is a loop of 0 trips. The guards
   are the L2 census ("nothing demanded is missing"), K4–K6 on the P4 input, and C2 (templates unchanged).
   Effect here: `qclaPRoundsInv` → `for 0 <= rv_d0 < lg - 1`, `qclaGRoundsInv` → `for 0 <= rv_d0 < lg`.

B. `dyadic-clocks` (new P6 option, `sysc_schedule.ml` `loop_at`, extends `trip-clocks`). The rule applies when the trip
   span T(v) mentions v and is not `clockable`, and T has a dyadic form: T = β + Σ α_i·a_i(v), with α_i ≥ 0 free of v
   and each a_i one of `A/2^E`, `(A/2^E + 1)/2` or `2^E`, where E = c ± v and A, c are free of v.
   Each atom is replaced by a telescoping step (one-sided majorant):
   - `A/2^E` → `(2*A)/2^E - A/2^E` (≥ A/2^E; at most 1 more per trip);
   - `(A/2^E + 1)/2` → `A/2^E - A/2^(E+1)` (exact: ceil(m/2) = m - floor(m/2));
   - `2^E` → `2^(E+1) - 2^E` (exact).

   A negative constant under a monus is dropped, which is sound because it only lengthens the step.
   Emit `for lo <= v < hi step S(v) ns` (S mentions v, so it prints `step`). The loop's total is the telescoped closed
   form, e.g. for E = c + v: `(2A)/2^E(lo) - A/2^E(hi-1)`; for E = c - v: `(2A)/2^E(hi-1) - A/2^E(lo)`.
   The total has no Σ, so ancestors' periods keep no Σ and stay `every`. An exact Σ step was considered and rejected:
   `Sys_ast.declared_step` makes any period containing Σ a `step`. That would turn the 418-window and
   606-multiplication loops into step loops, which C6 trips does not compare (`sysc_keep.ml:933`), K6 cannot time
   (`raise Exit`, `:876`; nested step loops are refused, `:1089`), and L3 lifts without a period
   (`sysc_listing.ml:1387`).

C. Prover facts (`sysc_prove.ml` with `Sysc_lin`; Lean `FormalRV/Compile/SysPasses/ProverFacts.lean`):
   F1 `A / 2^(e+1) = (A / 2^e) / 2` (Nat.div_div_eq_div_mul, pow_succ): canonicalizes dyadic quotients onto one floor
      chain, so the `/2` floor facts apply;
   F2 `2*(A/2^e) <= (2*A)/2^e` (Nat.mul_div_le_mul_div_assoc);
   F3 telescoping: `sumBelow (fun k => f (k+1) - f k) N = f N - f 0` for monotone f, and the antitone mirror
      (Finset.sum_range_tsub). Recognized in the `Sum` arm when the body is a difference of one f at w and w + 1,
      with monotonicity proved by F1 plus the floor facts.
   With these, C6 spans proves both the per-trip fit (existing `fits`, `sysc_keep.ml:2136`) and
   `Σ steps <= declared closed form`. Lean: `Spans.lean` already models `.clocked n step b` with bound
   `Σ step`; add the corollary bound = Φ n - Φ 0 for a telescoping step.

D. `sysc_keep.ml` `one` (C6 trips): report a declared-step loop whose fits are proved as "serial by fit" (trip k lies
   inside [C(k), C(k+1)); Lean `Spans.clock_prefix`), not as "not compared". Without this, the open count rises from 35
   to 41.

E. `scripts/regenerate_paper_listings.py`: CainXu2026 opts `+ ",presence-split,dyadic-clocks"`. GE2021 and Gidney2025
   are unchanged (both flags are off by default, so their listings stay byte-identical).

## 4. Other loops the rule would touch (if enabled)

`powerProduct` (`for 0 <= i < k: for 1 <= S < 2^i`) and `powerProductRelease` (`2^(k-1-i)`) in CainXu, GE2021 and
Gidney2025: their trip spans are geometric. At k = 5 the slots go from 75 to 26 (exact). That is 0.02 % of CainXu; GE2021's
VM-validated listing would change, so enabling the rule there needs a recompile and a VM rerun.

## 5. Not covered by S3 (adjacent findings)

- The doubled `maskedPhaseFlips` row pitch (30.48 %), with two exclusive guarded blocks charged as a sum, is a
  separate defect (record guards, not `Cases`).
- The report gives the program as "5.541×10¹⁸ s" (§1 item 2, §4.2 heading); `runtime_at_paper_point.txt` says
  5.541×10²¹ ns = 5.541×10¹² s.
