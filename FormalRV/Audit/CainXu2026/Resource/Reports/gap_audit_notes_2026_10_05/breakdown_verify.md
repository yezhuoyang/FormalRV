# Adversarial verification of the CainXu2026 runtime breakdown (key: breakdown)

Verifier scripts: `scratchpad/report2/breakdown_verify_work/v1.py` (independent env capture down the call chain,
`envs_v.pkl`), `v2.py` (call tree with multiplicities from a captured env). Analyst cache `breakdown_work/cache.pkl`
was reused read-only. Listing lines were read by `awk 'NR>=a && NR<=b ... NR>b{exit}'` on the single joined listing.
All numbers are DECLARED spans of the accepted listing (upper bounds that C6 proves the schedule respects,
`final_compile_run3.report.txt` L65), not VM measurements, unless marked MODEL.

## Re-derived and confirmed

- Exact identities (python on `runtime_breakdown_at_paper_point.txt`): cxModExp / cxMultiplication = 606.0 (remainder 0),
  cxMultiplication / cxMultiplyAdd = 2.0, cxMultiplyAdd / cxLaAt = 418.0 (remainder 0), cxLaAt - cxLaRunwayAt = 4 x 7,836,640,000 ns,
  lookup + adder + unlookup = cxLaRunwayAt exactly. 606 x 2 x 418 = 506,616. cxModExp = 99.98948 % of program end.
- Listing lines L3924366-69 (cxPhaseFixup loop `for 0 <= i < W every 3178816000*(2^(w-w/2)*2^(w/2)) + 2000 ns`, `when c[...]`,
  `call maskedPhaseFlips(...)`), L3924378-80, L3924383-87, L3924390, L3924394-95, L3924398 all as cited.
- `.prog`: `CainXu2026.prog/cxPhaseFixup.prog` second loop `for i < W: when c[cb+i]: maskedPhaseFlips(...)`: per-bit pass, OURS.
- Slots: 1,062,450,757,632 x 3.178816 s = 39,089,531 d (60.95 %); x 1.589408 s = 19,544,765 d (30.475 %);
  x 1.576424 s = 19,385,103 d (30.226 %); adder 506,616 x 928,798.454 s = 5,446,113 d (8.492 %).
- maskedPhaseFlips (L3919943-3922820): outer `case` on 2^kL vs 2^kH; rows `every 3178816000 ns` (L3919947, L3921385);
  inner `case` on the diagonal (arms `1:` L3919949 / `0:` L3920666; `1:` L3921387 / `0:` L3922104); each arm = one CZ loop
  `every 1589408000 ns` plus a 0-ns `skip`. Arms are mutually exclusive, so the row needs max = 1.589408 s; the pitch is the
  sum. `.qec` (`CainXu2026.qec/maskedPhaseFlips.qec` L6-L70, L75-L139): the two arms are two guarded loops rv_g1/rv_e1 with
  complementary bounds, consistent with "sequential sum of two exclusive guarded blocks". `grep -c pitch` in run3 stderr = 0.
- unaryQROMSegCoh arm `0:` L3911161-3911877: `for j < W every 1576424000`, CNOT under `for rv_g3 < T bit`, skip otherwise; timeline
  (prep 0-22.8 ms, Z ladders x24 at 30.641 ms, X ladders x24 at 29.721 ms, X-measure 24 x 1.131 ms) matches the analyst.
- QCLA (env at the point: qcla n = 2085, lg = 11): P/G/C rounds pitches = largest level; inverse rounds pitch = the s = 0 level
  the `case` skips (L3888376-3888405). Charged/needed: P 10,410/2,070 (5.03x), G 11,462/2,081 (5.51x), C 11,462/2,073 (5.53x),
  PInv 22,924/2,070 (11.07x), GInv 25,020/2,081 (12.02x). Per-level adder = 16,588 level slots + 4,170 InitG slots = 20,758
  Toffoli slots x 7.030869 s + InitP x3 + SumIn = 159,017 s (5.84x). Slack 769,782 s x 506,616 = 4,513,700 d = 7.04 %.
- Ladder arms (`arms_*.json`): Z max 30.641 ms / mean 14.19 ms (2.16x), X 29.721 / 8.83 (3.37x). Exact arms: lookup CNOT
  550.5 ms vs 1,448.7 ms declared (ctrl sel 144 = 57864 % 1480, Z 14.361 ms; target X mean 8.575 ms over 2048 targets);
  fix-up CZ 684.4 ms vs 1,470.8 ms.
- Toffoli slot (qclaInitG L3862033-3865691): request_magic at 0.1 ms (L3862035); three `when` fix-ups starting 2.3068, 3.8741,
  5.4415 s (L3863539, L3864254, L3864969), slot 7.030869 s. Expected at p=1/2: 4.67 s (MODEL).
- cxPhaseFixup X-measure (L3922823-3924363): three `call encodeYPlus` (L3922825, L3923332, L3923839), encodeYPlus spans
  4,071,372,000 ns (L3151), L1 report: encoder has 453,389 gates. 1,037,549,568 x 7.317332 s = 87,871 d.
- Trailing readout loop L3926679: trips 2*2086 + 1 = 4,173 x 0.760169 s = 3,172 s; start offset vs cxExpMeasure =
  (8811833000 - 6484735000) x 3029 = 7,048,779,842,000 ns = cxExpMeasure's span exactly. sysprog_span.py L243 reads only `  @` lines.
- 97 d: old report L13 ("time-efficient point (97 days...)"). 64,133,806 / 97 = 661,173.

## Corrections

1. Ladder share (BD-06, notes s.3): "~64 %" double-counts. 64 % only results if the adder's whole declared 8.49 % is treated as
   Toffoli work (92 % ladders), but 7.04 % of it is the idle QCLA pitch slack that BD-05 counts separately. Honest split of the
   declared time: ladders ~57.3 % (fix-up CZ 28.2 %, lookup CNOT 27.8 %, adder 1.3 %), idle ~37.5 % (30.48 % doubled row pitch +
   7.04 % QCLA level pitch), QEC rounds ~3.5 %, rest ~1.5 %.
2. Toffoli slots (BD-05): the declared adder holds 130,244 Toffoli slots of 7.030869 s (126,074 in rounds + 4,170 in two
   qclaInitG), not 123,989; "123,989 + 2,085 x 22.66 s" is an algebraic coefficient grouping (22.66 = 3 x 7.030869 + 1.567328).
   Needed with per-level pitches: 20,758 (~10 per bit), not "~25 k, ~12 per bit" (notes row 5). The QCLA's n is 2085.
3. BD-03 evidence: "the lookup's exclusive pair is not doubled" does not discriminate, because the lookup's other arm is a
   0-ns `skip` (sum = max). Discriminating evidence: (a) in maskedPhaseFlips both case arms are non-empty and the pitch equals
   their sum; (b) the QCLA inverse rounds charge the s = 0 level that their `case` skips, so the span ignores case selectors;
   while `case sel` in logicalLadder* is charged at the max arm. Cause stays UNCONFIRMED.
4. BD-09: the absence of a 240 ms batch is CONFIRMED, not UNCONFIRMED: machine `magic_state_latency_ns: 1000`, factory specs
   listing L171-174 (not 171-173) with `latency: 1000 ns`, `grep -c 240000000` = 0. The 240 ms batch exists only in the legacy R2
   compiler (`compiler/lib/legacy_r2/rules2.ml:1998`, env `FORMALRV_MAGIC_BATCH(_NS)`), used by the obsolete kernel runs; the
   staged compiler has no such option. The 1 us factory latency is our optimistic machine assumption (OURS, MODEL), harmless
   here only because Toffolis are serial (<= ~0.3 % even at 240 ms per CCZ; unary-iteration CCZs add ~1,440 d = 0.002 %).
5. BD-02 MODEL what-if 9,543 d uses the CZ at 1.589 s, i.e. it also assumes the doubled pitch is fixed; at today's pitch it is
   19,086 d. The 20.54 M d chain is consistent because it removes the pitch first.

## Missed

- The report the notes call "accepted by every checker" has `C5 allocation: 11146 separations proved, 40 not proved`
  (report L8-19: qclaPRounds/GRounds/CRounds(+Inv) trip separations and widths, cxIQFTRead), `C6 trips: ... 35 loops not
  compared` (L64), and L2 `38 census entries exceed the .qec demand`. C6 spans are fully proved (L65), so the time bounds stand,
  but "every checker accepted" should read "the compile completed; C6 spans 0 not proved; C5 40 not proved".
- Old report counted 504,192 lookup-additions for cxModExp (CAINXU_GAP_AND_SENSITIVITY_2026_10_02.md L16); the listing at the
  current Lean point gives 506,616 (numWinMul 418 at bits 2086). Any reuse of old per-addition ratios must note the change.
- Merge rounds: listing uses 24 rounds per merge (d = 24); the paper's surgery cycle is 2d/3 = 16 rounds (main.tex ~L211).
  OURS, ~1.2 % of the program at most (one third of ~3.5 %).
- Every logical ancilla (CNOT, CZ, |Y+> injection) takes a whole 5,278-qubit LP24 patch prepared in 22.8 ms before the merge,
  not overlapped with the previous slot; and each X-measure on a word bit uses three 4.07 s |Y+> encodings (453,389 gates each).
- Within maskedPhaseFlips, ppLow and ppHigh both lie in LP24 block 8 (12539..12602), which is why the `__par` rows are serial
  under the one-ancilla-per-block lowering.
- The 6.6e5 ratio compares a declared upper bound with the paper's estimate; it is not a measured slowdown.
