# CainXu2026 full listing: machine-spec sensitivity (2026-10-05)

Dimension: sensitivity. Read-only. Nothing compiled or replayed. Scripts and outputs are in
`report2/sensitivity/` (this folder's sibling). Listing = `scratchpad/final3/CainXu2026/CainXu2026.sysprog`
(md5 939f3f31…, 3,926,698 lines). Levels: COMPILED = declared span or literal of the accepted listing;
MODEL = my calibrated re-timing; PAPER = main.tex.

## 1. What the declared runtime is made of (COMPILED)

- Program end = sum of the seven top-level spans = 5,541,160,853,073,787,024,000 ns = 64,133,806 d
  (`sensitivity/linform2.py`, reproduces `Full/runtime_at_paper_point.txt` exactly; the slow
  indicator-table path `linform.py` gives the identical form).
- Linear form in the listing's time literals (`linform_fast.json`, `model_out.txt`):

| literal (ns) | what it is | share of end |
|---:|---|---:|
| 6,357,632,000 = 2 x 3,178,816,000 | unlookup grid cell (`maskedPhaseFlips` row pitch, listing l.3919947), x2 multiply-adds | 60.95 % |
| 3,152,848,000 = 2 x 1,576,424,000 | unary-QROM leaf, one CX per output bit (l.3911161) | 30.23 % |
| 28,123,476,000 / 14,061,738,000 / 45,319,874,000 | multiples of the QCLA Toffoli unit 7,030,869,000 (`qclaPLevel` etc.) | 8.40 % |
| everything else (QROM nodes, phase fixup, CX copies, coset, IQFT, measure) | | 0.42 % |

- cxModExp is 99.99 % of the end; coset 2 x 1,159 d, IQFT 4,426 d.

## 2. Calibrated model: each literal as machine-field counts

Tool: `sensitivity/explain2.py` (critical-chain explainer). The staged compiler schedules max-plus
with op durations = machine fields (compiler `qec_to_sys/sysc_listing.ml:83-91`: Gate1q, Gate2q,
Measure, Route, RequestAncilla=reset, Release=0, PauliFrameUpdate=frame; `sysc_listing.ml:1381`
record parity = frame_ns; decode = decoder_latency; request_magic = magic_state_latency). For every
literal span / loop pitch the tool walks back from the end time along items whose end equals the next
start, summing fields; loop pitches enter as (T-1) x pitch vector, and 24-trip loops also give a
per-round derivative.

Primitive blocks (all reproduce their literal exactly, `explain2_out.txt`):

| block | literal | chain |
|---|---:|---|
| stabiliser round `surfaceRound` (l.2033334) | 951,000 | reset + route + g1 + 22 g2 + meas (100+1+10+440+400 us) |
| `logicalLadderZ` (l.2142973) | 30,641,000 | route + 1,532 serial CZ (max over 1,480 cases) |
| `logicalLadderX` (l.3204501) | 29,721,000 | route + 1,486 serial CNOT |
| `logicalLadderY` (l.463120) | 41,621,000 | route + 2,081 serial 2q |
| lattice-surgery CX (`copyWindowTo`, l.3903100) | 1,567,328,000 | reset 121, g1 123, route 195, **g2 75,200**, meas 122, dec 1, frame 3 |
| QROM leaf CX (l.3911161) | 1,576,424,000 | reset 121, g1 123, route 171, **g2 75,146**, meas 145, dec 2, frame 3 |
| unlookup conditional CZ unit (l.3919950) | 1,589,408,000 | reset 121, g1 123, route 195, **g2 76,274**, meas 121, dec 2, frame 3 |
| QCLA Toffoli unit (`qclaPLevel`) | 7,030,869,000 | reset 484, g1 493, route 804, **g2 338,766**, meas 486, dec 7, frame 15 |

A CX = 4 x 24 rounds + 24 Z-ladder merge rounds + 24 X-ladder merge rounds + 24 cat rounds (752 us)
+ one decode wait + 3 frame updates. 96 % of it is serial two-qubit gates inside the ladders: each of the
24 merge rounds re-measures the logical operator with one ancilla and up to 1,532 CZ in sequence.

Composite literals (cxLaAt etc.) are integer combinations of these (decomposition column in
`model_out.txt`; e.g. 45,319,874,000 = 6 x 7,030,869,000 + 2 x 1,567,328,000 + 4,000).

Validation at the baseline machine:
- every primitive literal: exact (0 ns residual);
- program end: model 5,541,160,853,073,788,141,568 ns vs listing 5,541,160,853,073,787,024,000 ns,
  relative error 2e-16 (float rounding);
- unexplained ns on chains (spread proportionally): 0.005 % of the end;
- one structural assumption: the unlookup row pitch is 2 x the conditional unit (both case arms start
  at @0 and end at 1,589,408,000; the row pitch is 3,178,816,000, l.3919947-3920667). I model the second
  slot as an idle slot that scales with the unit. It is 30.5 % of the end.
- 0.16 % of the end (QROM internal nodes 17,548,947,000) is decomposed numerically, not structurally;
  its mix is the same ladder-dominated mix.
- Off-baseline error is not bounded by any compiled point (none exists). The model is the linear
  extension of the baseline critical chain; under max-plus, another branch can only overtake it, so for
  the same schedule structure the model is a lower bound. A recompile could also choose different pitches
  (`adaptive-pitch`).

## 3. Field shares and elasticities (MODEL on COMPILED)

| field | share of end = elasticity | +10 % at | 2x at |
|---|---:|---:|---:|
| gate2q_ns (20 us) | 0.958 | 22.1 us | 40.9 us |
| measure_ns (400 us) | 0.032 | 1.65 ms | 12.9 ms |
| reset_ns (100 us) | 0.0076 | 1.42 ms | 13.3 ms |
| decoder_latency_ns (1 ms) | 0.0012 | 81.8 ms | 809 ms |
| gate1q_ns (10 us) | 0.0008 | 1.31 ms | 13.0 ms |
| route_latency_ns (1 us) | 0.0001 | 0.85 ms | 8.5 ms |
| pauli_frame_update_ns (1 us) | 0.000002 | 52 ms | 520 ms |
| magic_state_latency_ns (1 us) | 0 below 30.66 ms slack | 8.35 s | 83 s |
| factories P | 0 (not in any loop bound) | — | — |
| rounds per surgery (24) | 0.993 | — | — |

The profile differs from the 2026-10-02 kernel report (gate layer 0.50, readout 0.32, decoder 0.05):
in the full listing the decodes are off the chain (one per CX unit) and the ladders dominate.

## 4. Sweeps, gap against 97 d and against the paper rescaled (MODEL)

Paper\* = 97 d x R(m) / 1 ms, R(m) = our compiled round (reset + route + g1 + 22 g2 + meas); the
paper assumes a 1 ms cycle (`main.tex:177`, `:226`). Ranges: Rydberg CZ pulse alone ~0.2 us up to
1 ms when each serial gate needs an atom move (motion and readout "100 us to several ms",
`main.tex:177`); readout 1 us (cavity) to 5 ms (imaging); reset/reload 1 us to 5 ms; decoder 10 us
(FPGA) to 100 ms.

gate2q_ns:

| gate2q | runtime d | gap / 97 d | paper\* d | gap / paper\* |
|---:|---:|---:|---:|---:|
| 0.2 us | 3.29e6 | 33,968 | 50.0 | 65,906 |
| 1 us | 5.75e6 | 59,310 | 51.7 | 111,275 |
| 5 us | 1.80e7 | 186,018 | 60.2 | 299,545 |
| 20 us (base) | 6.41e7 | 661,173 | 92.2 | 695,240 |
| 50 us | 1.56e8 | 1,611,484 | 156 | 1,000,301 |
| 200 us | 6.17e8 | 6,363,040 | 476 | 1,295,671 |
| 1 ms | 3.08e9 | 31,704,672 | 2,184 | 1,408,408 |

measure_ns 1 us .. 5 ms: 6.21e7 .. 8.78e7 d (gap 640k .. 905k; gap/paper\* 1.16M .. 163k).
reset_ns 1 us .. 5 ms: 6.37e7 .. 8.79e7 d. route 0.1 us .. 5 ms: 6.41e7 .. 1.02e8 d.
decoder 10 us .. 100 ms: 6.41e7 .. 7.20e7 d (gap 660k .. 742k). gate1q 0.1 .. 100 us: +-0.7 %.

magic_state_latency (piecewise): every CCZ/T request has 30.66 ms slack before its patch is first used
(`magic_slack.py`; 61.3 and 72.5 ms at two sites); 66.6e9 serial CCZ/T units lie on the chain
(131,473 per lookup-addition). 100 ms: +0.08 %; 240 ms (paper's factory time, unpipelined): +0.25 %;
1 s: +1.2 %. The listing charges 1 us, not 240 ms: no 240000000 or /1160 literal anywhere; the
`factory`/`factory_ccz` specs have latency 1000 ns (listing l.171-174, `Full/CainXu2026.machine`).

Rounds per surgery (d/dT of every 24-trip loop; 24 rounds carry 99.29 % of the end):
13.33 (paper's 2d/3 at d = 20, `main.tex:211,766`): 0.559x, 3.58e7 d, gap 369,399;
16 (2d/3 at our d = 24): 0.669x; 20: 0.835x; 24: 1x.

Joint scenarios: optimistic (0.2 us CZ, 10 us readout, 1 us reset, 0.1 us 1q/route, 10 us decoder):
round 15.6 us, 673,024 d, gap 6,938 vs 97 d, 444,769 vs paper\* (1.5 d); plus 13.33 rounds:
376,090 d, gap 3,877. Pessimistic (200 us per 2q incl. transport, 1 ms readout, 500 us reset,
100 us route, 10 ms decoder): 6.24e8 d, gap 6.4e6.

Factories: P = 1160 appears only as `factories: 1160 total` (listing l.2 and spec lines); no loop bound
uses it (case labels 1159/1160 are logical indices). Every Toffoli unit is serial (`for r < n/2^s every
7030869000`), so the listing never needs more than about one CCZ at a time. Changing P does not
change this listing's time; the paper's time scales with P (97 d at 1,160, 870 d at 100), so the gap
is 661,173x at P = 1,160 and 73,717x at P = 100 for the same compiled program.

## 5. How loose the declared spans are (COMPILED structure, MODEL factors; owner OURS)

The listing's loops have fixed pitches, so the declared span is the listing's own timeline; it is an
upper bound for a data-dependent execution:
- QROM leaf: `for j < W every 1576424000` with an inner `for rv_g3 < T-bit` (l.3911161-2): bits that
  are 0 still take a full CX slot. About 0.5x if half the table bits are 1.
- Unlookup: two unit slots per grid cell, one at most used, and bit-conditional (l.3919947-3920667):
  about 0.25x.
- Ladders charged at the maximum case: Z 1,532 CZ vs mean 710 (0.46), X 1,486 vs mean 442 (0.30)
  over the 1,480 logicals (`vectors.json` ladders). Each merge round uses the declared maximum.
- QCLA rounds charged at the first level's size: `qclaPRounds` spans 7030869000*((lg-1)*(n/2-1))
  against Σ_s 7030869000*(n/2^s - 1) for its levels; at n = 2,086, lg = 11 that is 10,420 vs 2,070
  Toffoli slots (5x).
- Structural serialisation that the machine cannot fix: each ladder is a chain of up to 1,532 CZ on one
  ancilla; all CX/CCZ units run one after another; unfused fan-outs (README: `fuse-fanout` not applied)
  make the lookup W x 2^w serial CX.

## 6. Capacities (COMPILED report + MODEL)

- Machine: all capacities 1e12 (`Full/CainXu2026.machine`). C6 capacity: 10,221 scheduled segments
  within every service; C6 qubits: data register (ctrlWire+1480)/1480 x 5,278 = 211,120
  (`final_compile_run3.report.txt`).
- Background maintenance contract: block 5,278, measure_qubits 3,822, 1 decoder per idle block, round
  951 us (listing l.169-170). With 40 data blocks: 152,880 measure qubits.
- MODEL peak: 211,120 + 152,880 = 364,000 before the active unit (about 16-30k: CCZ patch 15,834 +
  257 workspace (factory_ccz spec), logical-ancilla patch 5,278, two round ancilla sets 2 x 3,822).
  About 3.6-3.9x the paper's 102,000.
- A ~102k-atom machine cannot hold the data register (211,120 > 102,000): no schedule without a
  recompile with a narrower program. Owner: OURS (57,865-wire layout on 40 LP24 blocks); LP24's rate
  (0.28) is close to the paper's, so the code is not the cause.
- Other capacities: the schedule is serial, so gate, decoder and factory demands are those of one unit
  plus maintenance (40 decoders). Nothing binding can be derived without a capacity-checked replay.

## 7. What the listing cannot answer without recompiling

factories P (only a capacity; no batching in the listing); every capacity (all unlimited);
rounds per surgery (literal 24 in every merge/round loop); a real factory or batch latency (charged
1 us); any re-pitching the compiler would choose at other latencies (`adaptive-pitch`); transport as
its own field (only `route_latency_ns` per route op, or folded into `gate2q_ns`); `decoder_window_rounds`,
`decoder_bandwidth`, `classical_memory` (unset).

## 8. Side finding

The listing's own `spec program` (l.167-168) has `runtime: 4000000000000000000 ns` (46,296 d); the
declared end is 5.54e21 ns, 1,385x over. The compile report lists no runtime-contract check ("VM admission
and Lean certification are separate checks"), so a VM admission against this sysspec would refuse.
Owner OPEN.
