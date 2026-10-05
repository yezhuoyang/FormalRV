# Verification of the attribution findings (CainXu2026, full compiled listing)

Verifier: adversarial re-derivation, 2026-10-05. Read-only on the repository. Work files in
`report2/attribution_verify_work/` (`leaf.py`, `summ.py`, `s4_check.py`/`.out`).

- L:n means a 1-based line of the joined listing `scratchpad/final3/CainXu2026/CainXu2026.sysprog`.
- Labels: COMPILED = a declared span. MODEL = arithmetic on top of COMPILED. PAPER = `main.tex`.
- Declared spans are upper bounds; the C6 check proves the schedule stays within them
  (`final_compile_run3.report.txt:65`, 3,911,983 ends, 0 not proved). The listing is a static schedule, so the
  declared program span is its makespan.

## Re-derived and confirmed

- **Count and allowance (ATT-01).**
  - Loops: L:3924390 (`for k < numWinMul`), L:3924394-5 (2 × `cxMultiplyAdd`), L:3924398 (`for m < qecParam28`).
  - cxModExp/cxMultiplication = 606.0, from `runtime_breakdown_at_paper_point.txt:19-22`. That gives
    506,616 lookup-additions.
  - 97 d / 506,616 = 16.543 s. 64,133,806/97 = 661,173×. The rest adds 6,744 d.
- **Shares (ATT-02, ATT-03, ATT-04).** The terms re-evaluated in `attribution_eval.out` match:
  - phase fix-up 6,666,460 s;
  - fan-out 3,306,001 s, which is the `rv_span` argument at L:3924378;
  - adder 928,798 s declared against 159,017 s packed. The level sums check: Σ_{s=1..10}(2085/2^s − 1) = 2,070
    Toffoli slots.
  - S1 and S2 factors: 1.43 then 7.88, or 2.56 then 4.40.
  - The Rounds spans run 10-11 % past their block ends.
- **Ladder weights (ATT-05).** The ladder weights are confirmed:
  - Z: max 1,532 (30.641 ms = 1,532 × 20 µs + 1 µs), mean 710.5;
  - X: max 1,486, mean 442.3;
  - the overstatement against the mean is 2.09× for Z and 3.14× for X;
  - the |Y+> encoder takes 4.071 s.
- **Paper premises (ATT-08, ATT-09, ATT-10).**
  - The arithmetic is confirmed: 24/13.33 = 1.8; the per-lookup-addition costs are 33.8-79.2 s, giving 198-464 d.
  - `main.tex:766` says 3 τ_s = 2d at d = 20. `main.tex:751` says the adder is a proxy and that a log-depth lookup
    is only cited.
  - `time_gap_verify.md:74` gives the floor as 0.99-1.22×.
- **Unquantified (ATT-15).** pipeline-carry is refused (`Full/README.md:23-24`; `QPPM_TO_QEC_PASSES.md:1096`
  records it as an OURS defect).

## Main correction: S4 is a per-merge factor, not a per-unit factor

The CX and Toffoli timelines in the listing contain non-merge work that S4 does not shorten.

**CX: 1,576.4 ms, of which 82.1 ms (5.2 %) is not merge work** (fan-out leaf L:3911161-3911867). In order:
- |+> patch preparation, 24 rounds × 0.951 ms (L:3911166);
- ZZ ladders, 24 × 30.641 ms (L:3911172), then 24 rounds (L:3911364);
- XX ladders, 24 × 29.721 ms (L:3911375), then 24 rounds (L:3911568);
- patch Z readout, 24 × 1.131 ms cat rounds plus 24 rounds (L:3911579, L:3911863).

ZZ + XX = 758.2 + 736.1 = 1,494.3 ms; the remaining 82.1 ms is the non-merge part.

**Toffoli: 7,030.9 ms, of which 273.2 ms (3.9 %) is not merge work** (`attribution_g_qclaPLevel.txt`).
- The CCZ part has 3 merges and ends at 2,306.8 ms.
- Three `when` fix-up arms follow, each 1,567-1,589 ms: a prep, 2 merges and a readout.

**What S4 gives on its own** (`s4_check.out`). With a merge at 24 × r and r = 1.0-1.5 ms:
- a Toffoli shrinks ×14.4-11.8 and a CX ×12.1-10.2;
- S4 on T3 is ×14.5-12.0 (×13.1 at r = 1.25), not ×21-31;
- S1-S4 together give **×657-797, not ×1,373**;
- the result is **8.0e4-9.8e4 d (8.9e4 at r = 1.25), 829-1,006× of 97 d, not 4.7e4 d / 481×**.

**Reaching 4.7e4 d needs a further OURS item, S5, that the attribution does not list.** S5 is worth about ×1.9:
- fold or prefetch the patch preparation;
- read out the patch transversally;
- take the CCZ fix-ups off the data (twisted readouts and a mergebatch).

The old fork had exactly these passes (`te/GAP_LEDGER.md:42-48`):
- PLUS_FOLD_ROUNDS: 524.8 → 415.4 s;
- CCZ_TWIST and QEC_BATCH: 656.9 → 462.3 s; the adder went 26.9 → 12.5 s.

The g35_bser cross-check (6,792 s per lookup-addition) therefore corroborates S1-S5, not S1-S4. It was also a
reduced kernel with qopt `.qppm` rewrites, so it is weak evidence.

**Consequences:**
- **ATT-07.** The H4 step is ×88-200 when measured from the S1-S4 state, and ×46-105 only after S5.
- **ATT-07 owner.** Part of the Toffoli's ×3.07 is the three serial fix-ups. These are removable by OURS passes
  (CCZ_TWIST/QEC_BATCH) without H4, so that part is not OPEN.
- **ATT-07, conventional surgery.** With conventional surgery, parallelism per LP24 block is at most about 1.9
  with the declared representatives and 7.8 with balanced ones (`GAP_LEDGER.md:167-176`). The rest of H4
  depends on the unconstructed joint high-rate surgery.
- **"After S4" figures.** These become about 2× larger: coset preparation about 165-200 d instead of 93 d; IQFT
  about 340 d instead of 177 d (MODEL).

## Other corrections

- **ATT-02.**
  - The masked phase-flip cell is a 1.589 s CZ (the CZ arm ends at 1,589,408,000 ns) in a 3.179 s slot.
    L:3919946-3919950 shows the cell pitch at 3178816000 and the guarded CZ loop at 1589408000.
  - So the 61 % share also contains about 2× of pitch slack, besides the table-bit guard and the `when c[i]`
    guard. The expected work is about 1/8 of the declared span.
  - ATT-14's "masked flips about 2x" understates this.
- **ATT-11 (compiled values confirmed).**
  - `mulFromLowConst.prog` is low multiply, swap, then `mulAccConst` by −N⁻¹ over all bits. The full-width step
    uncomputes the in-place multiplication.
  - The "cm additions, 5.6 d" alternative needs a different way of disentangling j, and none is shown.
  - The figure after S4 inherits the S4 error.
- **ATT-12.**
  - tSynth is nonzero only at table indices 3-30, which are rotation distances k = 1-28. The call index is k + 2.
    The finding's "beyond index 32" is wrong.
  - The 2,553,828 rotations come from p mod nA with nA = 2,026: Σ = 2,051,325 + 502,503.
- **ATT-13.** The fork went 462.3 → 186.9 s (2.47×), but that includes R2 scheduling flags. Those flags are
  FAN_MERGED_ROUND (×1.154) and GROUP_IDLE_CONCURRENT/FAN_PARENT_CELLS (×1.235). M1-M4 proper:
  - M1+M2: 400.5 → 325.5 s (×1.23);
  - M3+M4: 263.4 → 186.9 s (×1.41);
  - together about **×1.73** (`GAP_LEDGER.md:76-87`).
- **ATT-09, A3.**
  - The paper's own rule at `main.tex:680` also has 4(2q_a + q_w) τ_s, which is 8,272 τ_s, about 110 s per
    lookup at 13.33 ms. A3's upper end omits it. The omission is defensible only because the time-efficient
    architecture has no memory I/O; that should be stated.
  - A3 is defined as (198-464)/97, which leaves no room for the A4 floor. A4 must be 1.0 for the ladder to close.

## Missed

- The non-merge per-surgery overhead (S5) is OURS and worth about ×1.9 at the post-S4 level. It covers the
  patch preparation, the patch readout, the CCZ-patch readouts, the serial fix-up arms and decode gaps. It is
  not in the ladder.
- The masked-flip cell pitch is 2× its CZ (an OURS compiler slack).
- The 2.47× of M1-M4 includes R2 scheduling flags.
- There is a bound on parallelism without H4 (≤ 1.9-7.8× per block).
- Decoder latency is 1 ms per feed-forward step; it is among the fixed costs and is not attributed.
- The I/O term of `main.tex:680` is omitted.
