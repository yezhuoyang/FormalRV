# CainXu2026 breakdown: where the 6.41e7 declared days go (key: breakdown)

Listing: `scratchpad/final3/CainXu2026/CainXu2026.sysprog` (362.7 MB, md5 939f3f31..., accepted by every checker,
`Resource/System/Full/final_compile_run3.report.txt`). Point: `Resource/System/Full/CainXu2026.paper_point.inputs`.
Every number below is a DECLARED span of that listing (COMPILED) unless labelled MODEL or PAPER. A declared span is
an upper bound that C6 proves the schedule respects ("C6 spans: 3911983 ends proved within their unit's declared
span, 0 not proved"); it is not a VM measurement and says nothing about how tight the bound is. Section 4 measures
how loose it is.

Tools (all in `scratchpad/report2/breakdown_work/`, read-only on the repo, each run < 2 GB):
`idx.py` (gadget line index -> `idx.tsv`), `lib.py` (one streaming pass, caches headers + application bodies),
`terms.py` (exact additive split of a span), `classes.py` (span grouped by unit-cost coefficient), `descend.py`
(call tree with loop multiplicities), `envs.py` (call arguments of each gadget at the point), `arms.py` (lengths of
every `case sel` arm of the logical ladders), `outline.py` (body outline with gate runs collapsed), `final_table.py`.
Line numbers `Lnnnnnnn` are lines of the joined listing.

## 1. Call tree and multiplicities (COMPILED, exact identities)

```
program 64,133,806.2 d
  cosetPrepFromZero x2        1,159.0 d each       (0.0036 %)
  hadamards                       0.23 d
  cxModExp                64,127,062.1 d           (99.9895 %)
    loop m < 606, pitch = cxMultiplication span (L3924398)          606 x 105,820.23 d
    cxMultiplication = cxMultiplyAdd + cxMultiplyAdd (L3924394-95)   2 x 52,910.12 d
      loop k < 418, pitch = cxLaAt span (L3924390)                  418 x 126.5792 d
        cxLaAt = 4 x copyWindowTo (7.84 s) + cxLaRunwayAt (L3924383-87)
          cxLaRunwayAt = unaryQROMSegCoh 38.4717 d + qclaRunwayAddC 10.7500 d + cxUnlookup 77.3572 d (L3924378-80)
  cxIQFT                       4,425.8 d           (0.0069 %)
  cxExpMeasure                     0.08 d
```
Checked numerically (descend/table scripts): cxModExp/cxMultiplication = 606.0, cxMultiplication/cxMultiplyAdd =
2.0, cxMultiplyAdd/cxLaAt = 418.0, cxLaAt - cxLaRunwayAt - 4*copyWindowTo = 0, and lookup + adder + unlookup =
cxLaRunwayAt to the nanosecond. So 506,616 lookup-additions run strictly one after another and nothing inside
one overlaps its neighbours: question (b) is answered YES, fully serial (see section 5).

## 2. Component table (COMPILED; program = 5,541,160,853,073.8 s = 64,133,806.2 d)

| # | Component (leaf unit) | Executions | Each | Total | Share | Owner |
|---|---|---:|---:|---:|---:|---|
| 1 | Phase-fixup CZ slot: maskedPhaseFlips row, one per (measured word bit x address) | 1,062,450,757,632 | 3.178816 s | 39,089,531 d | 60.95 % | OURS |
| 1a | ... of which the CZ itself (1.589408 s) | same | 1.589408 s | 19,544,765 d | 30.48 % | OURS |
| 1b | ... of which idle: row pitch = 2 x the CZ | same | 1.589408 s | 19,544,765 d | 30.48 % | OURS (compiler) |
| 2 | Lookup CNOT slot: unaryQROMSegCoh leaf, one per (word bit x address) | 1,062,450,757,632 | 1.576424 s | 19,385,103 d | 30.23 % | OURS |
| 3 | QCLA adder qclaRunwayAddC (2086 bits; 123,989 Toffoli slots of 7.030869 s + 2,085 x 22.66 s + small) | 506,616 | 928,798.45 s | 5,446,113 d | 8.49 % | OURS |
| 4 | Unary-iteration internal node (CCZ-AND, CNOT, uncompute) | 518,268,168 | 17.548947 s | 105,267 d | 0.164 % | OURS |
| 5 | cxPhaseFixup X-measurement of each word bit (logical H = three |Y+> injections, encodeYPlus 4.07 s) | 1,037,549,568 | 7.317332 s | 87,871 d | 0.137 % | OURS |
| 6 | powerProduct x2 + powerProductRelease x2 per unlookup | 506,616 | 2,215.9 s | 12,993 d | 0.020 % | OURS |
| 7 | cxIQFT (89,940 synthesized controlled rotations, 90.8 M synthesis steps, ~4.2 s per step) | 1 | 3.82e8 s | 4,426 d | 0.0069 % | OURS |
| 8 | cosetPrepFromZero (2,124 controlled Cuccaro additions of 2,086 bits; 13.25 + 9.34 s per bit) | 2 | 1.0014e8 s | 2,318 d | 0.0036 % | OURS |
| 9 | copyWindowTo (5 CNOT slots of 1.567 s) | 2,026,464 | 7.84 s | 184 d | 0.0003 % | OURS |
| 10 | hadamards (3,029 x 6.48 s), cxExpMeasure | 1 + 1 | | 0.3 d | ~0 | OURS |

Rows sum to the program end within 30 s (rounding of row 6). Evidence: `terms.py cxModExp` (27 terms, exact sum),
`classes.py` for rows 3/6, `final_table.py` for the table, `runtime_at_paper_point.txt` for rows 7, 8, 10.
The three sub-gadgets the brief named: lookup 38.47 d = 38.30 d of CNOT slots (2,097,152 x 1.576424 s)
+ 0.21 d of internal nodes (1,023 x 17.55 s); unlookup 77.36 d = 77.16 d phase-fixup CZ slots (2,097,152 x
3.178816 s) + 0.17 d X-measurements (2,048 x 7.317 s) + 0.03 d power products; adder 10.75 d.

## 3. Leaf anatomy: every unit is a few memory-code merges, and each merge is 24 serial ladders

Lookup CNOT slot, 1.576424 s (unaryQROMSegCoh arm `0:`, L3911161-3911875):
- 0 -> 22.9 ms: logical ancilla |+> (H on 5,278 qubits + 24 surface rounds of 0.951 ms);
- 22.9 -> 762.4 ms: ZZ merge with the control: `for rv_s < 24 every 30641000 ns: call logicalLadderZ(...)` (739.5 ms);
- 762.4 -> 785.2 ms: 24 rounds; 785.2 -> 1,502.6 ms: XX merge with the target, 24 x logicalLadderX at 29.721 ms (717.4 ms);
- 1,502.6 -> 1,525.5 ms: 24 rounds; 1,525.5 -> 1,552.6 ms: X measurement of the ancilla (24 x 1.131 ms);
- 1,552.6 -> 1,576.4 ms: 24 rounds, decode (1 ms), frames.
Ladders 1,456.9 ms (92.4 %), QEC rounds 4 x 22.824 = 91.3 ms (5.8 %), ancilla X-measure 27.1 ms (1.7 %).

Phase-fixup CZ, 1.589408 s (maskedPhaseFlips arm, L3919950-3920663): two Z-ladder merges (2 x 739.5 ms = 93.1 %),
4 x 24 rounds (5.7 %), ancilla measure 18 ms. Toffoli slot, 7.030869 s (qclaInitG trip, L3862033-3865691): request
|CCZ> at 0.1 ms, first merge at 0.12 ms (no magic wait: machine `magic_state_latency_ns: 1000`), three merges
(2 Z, 1 X ladders) to 2.3068 s, then three conditional Clifford fix-ups `when c[...]` at 1.567, 1.567, 1.589 s,
all charged (L3863539, L3864254, L3864969).

`logicalLadderZ/X/Y` (`case sel` over the 1,480 logicals of a 5,278-qubit LP24 block; L2142973, L3204501, L463120):
one ancilla qubit, one 20 us CZ/CNOT per qubit of the chosen logical representative, strictly sequential. Its
declared span is the longest arm: Z 30.641 ms (1,533 gates), X 29.721 ms (1,487), Y 41.621 ms (2,082). `arms.py`:
arm lengths range Z 2.54-30.62 ms (mean 14.19 ms), X 2.46-29.70 ms (mean 8.83 ms).

Program-level share by physical activity (from the shares above x anatomy, MODEL arithmetic on COMPILED inputs):
serial single-ancilla logical ladders ~64 %, idle doubled pitch 30.5 %, QEC rounds ~4 %, everything else ~1.5 %.
Magic-state waiting is 0 % (UNCONFIRMED versus the brief's "240 ms factory batch charged via compiler": no
240,000,000 ns literal and no batch wait appears in the listing; the listed factory latency is 1,000 ns. Even a
240 ms wait per CCZ would add <= 3.4 % to Toffoli slots, which hold ~8.6 % of the time).

## 4. How loose the declared spans are (question c)

| Source of looseness | Where | Effect on the declared span | Share of program affected | Level | Owner |
|---|---|---|---:|---|---|
| maskedPhaseFlips row pitch is 2 x its CZ (two mutually exclusive grid-pass arms, each one 1.589 s CZ, appear to be summed, not maxed) | rows `every 3178816000` (L3919947, L3921385) vs CZ `every 1589408000` (L3919950); `.qec` has two exclusive guarded blocks per row; the lookup's exclusive pair (CNOT, `skip`) shows no doubling | exactly 2x on row 1 | 30.48 % pure idle | COMPILED (cause UNCONFIRMED) | OURS (compiler P6) |
| QCLA round loops charged at the largest level for every level | qclaPRounds pitch 7.03 s x (n/2-1), levels (n/2^s - 1); inverse rounds pitch 7.03 x (n-1) and 7.03 x n = the s = 0 level, which the `case` skips (L3888376-3888405) | P/G/C rounds 5.0-5.5x, inverse rounds 11.1-12.0x; adder 928,798 s -> 159,016 s (5.84x) with per-level pitches | 7.04 % slack | COMPILED + MODEL | OURS (compiler) |
| Data-dependent slots charged in full: lookup CNOT only when the table bit is 1 (`for rv_g3 < T[..]>>..%2`, L3911162); phase fix-up only when the measured bit is 1 (`when c[...]`, L3924368) and the Tbar bit is 1 | every bit and every word charged | ~2x on the lookup, ~4x on the fix-up for uniform bits | 91 % | MODEL (expected case) | OURS (static schedule) |
| Toffoli Clifford fix-ups charged in full | 3 `when` blocks = 4.72 of 7.03 s | expected 4.67 s at p = 1/2 (1.5x) | ~8.6 % | MODEL | OURS |
| Ladders charged at the heaviest logical of the block | `case sel` max arm | lookup CNOT: exact arms (control sel 144: 14.36 ms; targets mean 8.57 ms) give 550 ms of ladders instead of 1,449 ms; fix-up CZ 684 ms instead of 1,471 ms | ~90 % | COMPILED (arm table) + MODEL | OURS (compiler) |
| `tablemax` | appears only in ancilla/record addressing (C5 messages for cxIQFTRead), in no span and no loop pitch | none on time | 0 | COMPILED | n/a |
| Conservative-pitch diagnostics | none in `final_compile_run3.stderr.log` or any `Full/*.log` | | | COMPILED | |

The checker proves "ends within declared span" only; none of these slacks is reported by any checker.
`sysprog_span.py` only reads the program's top-level `  @` lines: the trailing readout loop (L3926679, 4,173 trips
x 0.760169 s = 3,172 s, starting after cxExpMeasure) is outside its "program end" (0.04 d, 6e-10 relative; tool note).

## 5. Answers to the three checks

(a) Unlookup = 2.01 x lookup. CONFIRMED in the compiled listing: cxPhaseFixup loops `for 0 <= i < W` (L3924366)
and under `when c[336*i + rv_qrec + 334]` calls maskedPhaseFlips(w/2, w-w/2, ppLow, ppHigh, W*tOff*2^(w/2) +
i*2^(w/2)) (L3924369): a full 2^w-cell phase pass per measured word bit, W = 2,048 passes, faithfully compiled from
our `.prog` (`CainXu2026.prog/cxPhaseFixup.prog`, second loop). That makes the fix-up's slot count W x 2^w =
2,097,152, the same as the lookup's CNOT slots; the factor 2.0165 = 3.178816 / 1.576424 is the per-slot cost:
the CZ (1.589 s, two Z-ladder merges) is about the CNOT (1.576 s), and the row pitch doubles it. Correct
measurement-based uncomputation needs one pass over 2^w cells with the classically combined parity table
f(x) = m . T(x): 506,616 x 1,024 x 1.589 s = 9,543 d instead of 39.09 M d (MODEL), whether our `.qppm`/`.prog`
language can express a run-time-computed table is OPEN.

(b) Fully serial: YES (exact identities in section 1). 606 multiplications x 2 multiply-adds x 418 windows, each
lookup -> add -> unlookup, with loop pitch equal to the full callee span. Within units, the 2,048 word-bit CNOTs of
one address are serial (no fan-out: compiler gap `fuse-fanout`, Full/README.md), the `__par` rows of
maskedPhaseFlips are serial (one LP24 block), and the Toffolis of one QCLA level are serial. Serial
multiplications are a data dependency and match the paper's own sequential-PPM cost model (owner NONE); the rest
is ours.

(c) Section 4. Removing only the two compiler slacks that are visible in the listing itself (doubled row pitch,
max-level QCLA pitch) gives 40.08 M d; adding the once-per-unlookup fix-up gives 20.54 M d (MODEL, both). The
remaining 20 M d is the unfused lookup (19.39 M d) built from 2.1 M serial two-merge CNOTs per lookup, each
92 % serial ladders.

## 6. Top-10 time sinks (declared, share of 64,133,806 d)

1. Per-bit phase fix-up, CZ work: 19.54 M d, 30.48 % (OURS, program `cxPhaseFixup.prog`).
2. Doubled maskedPhaseFlips row pitch (idle): 19.54 M d, 30.48 % (OURS, compiler).
3. Lookup word-bit CNOTs, unfused: 19.39 M d, 30.23 % (OURS, compiler `fuse-fanout` refusal + program).
4. QCLA rounds at max-level pitch (slack): 4.51 M d, 7.04 % (OURS, compiler).
5. QCLA honest Toffoli work (~25 k Toffoli slots per 2,086-bit add, ~12 per bit): 0.93 M d, 1.45 % (OURS, program choice).
6. Unary-iteration internal nodes: 105,267 d, 0.16 % (OURS).
7. X-measurements via logical H (three |Y+> injections each 4.07 s): 87,871 d, 0.14 % (OURS, lowering).
8. Power products: 12,993 d, 0.020 % (OURS).
9. cxIQFT: 4,426 d, 0.0069 % (OURS: coherent IQFT, ~30 separately synthesized controlled rotations per qubit).
10. Coset preparations: 2,318 d, 0.0036 % (OURS: schoolbook constant multiplication).
Cross-cutting leaf: the single-ancilla serial logical ladder (24 per merge, charged at the block's heaviest
logical) holds ~64 % of the whole declared time (OURS, lowering; OPEN: the paper relies on low-weight memory
logicals from the unpublished zheng2026high and on graph-based ancilla systems, main.tex L209, L452-455; the paper's PPM is 2d/3 rounds, L211,
while the listing uses 24 rounds per merge, which is only ~4 % of the time).

PAPER comparison only: the audited time-efficient claim is 97 days (old report); the declared listing is 6.6e5 x
that, but most of the factor is ours (rows 1-4 above), not the author's.
