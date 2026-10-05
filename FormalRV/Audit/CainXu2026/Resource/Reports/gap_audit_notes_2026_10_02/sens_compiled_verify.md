# sens_compiled_verify: adversarial check of the "sens_compiled" findings

Date 2026-10-02. Read-only. Nothing compiled, built or replayed. `te/` = `compiler/_scratch/cainxu-sys-20260926/te/`.
All checks below were re-derived from primary files (paper `Library/2603.28627/source/main.tex`, run directories,
the audited stage folder, `CainXu2026.vm.json`, VM source `compiler/_scratch/vm_bigint/v45mem/resource_vm.ml`).

## Overall

The reader's numbers are almost all right: every span, every paper quote and every arithmetic step I re-derived
matches. The corrections are about counts, attribution and how far two data points can be pushed.

| id | verdict | one-line reason |
|---|---|---|
| SC-1 | CORRECTED | machine diff is 75 identical + 8 frame_update + 2 varied, not 73 + 10 + 2; old kernel is invalid on two grounds, not one |
| SC-2 | CORRECTED | spans right; "affine" is cited from a different compiler source; two points give a secant slope only; attribution is mixed |
| SC-3 | CONFIRMED | spans right; add that the base flag set lacks MERGE_ROUTE_ONCE |
| SC-4 | CORRECTED | still MODEL; the upper bound uses a 1.01 ms round although the reader's own note says pk20 rounds are 1.32-1.5 ms |
| SC-5 | CORRECTED | timeline exact; the 25 layers are our colouring (lower bound 14), so the "20 us per layer" requirement is partly OURS |
| SC-6 | CONFIRMED | 16 fields, 2 with points |
| SC-7 | CONFIRMED | 14,705 occurrences on 9,775 lines; 4.5 s is an all-serial upper bound |
| SC-8 | CONFIRMED (upgraded) | I traced the VM source: the reader's "unconfirmed" units reading is correct |
| SC-9 | CONFIRMED | quotes right; 257 stays unexplained; the repo's own proposed machine for this point differs from the audited one |
| SC-10 | CONFIRMED | spans right; attribution should say the 14.7x is an upper bound produced by our serial fallback |
| SC-11 | CONFIRMED (upgraded) | I read the component schedule: one 1 ms route per check, serial; the reader's inference holds |

## SC-1

Re-ran a diff of all 85 `te/sw/*/cx.machine` against `te/cx_buffered.machine`:

- 85 directories, 59 with `cx.sysprog`: confirmed.
- **75 identical**, **8** add `frame_update_ns: 1000 ns` (pk17_m1234, pk17_m124, pk18_m1234, pk19_m12, pk19_m1234,
  pk19_m124, pk20_m1234, pk20_m124), 1 `dec10ms`, 1 `route100us`. The finding says 73 and 10; the reader's own
  section 7 table lists 8. Conclusion unchanged.
- "Byte-identical" in notes section 3 is loose: `CainXu2026.machine` and `sw/pk20_m1234/cx.machine` are 936 bytes
  (CRLF), `te/cx_buffered_frame.machine` is 928 bytes (LF). Identical after removing CR.
- Old kernel validity. `te/sweep.sh` (base, dec10ms, route100us) sets `PIPELINE_CAT` and `MERGE_IDLE` and does
  **not** set `MERGE_ROUTE_ONCE` (only `sweep2.sh` does). `te/VM_STATUS.md:17-19`: "`PIPELINE_CAT` is valid only
  together with `MERGE_ROUTE_ONCE`: without it, each round's route over the operands overlaps the previous round's
  parent-block round." So the 1338 s generation fails VM admission on two separate grounds; the reader names one.
- The binary is not logged; `qecsys_cx14.exe` (mtime 09-27 05:19) is the script default. Inference, as the reader says.
- The project already recorded both points: `te/GAP_LEDGER_v2.md:40-41` ("route latency 1 -> 100 us | 1338 -> 1348 s
  (+0.7%)", "decoder latency 1 -> 10 ms | 1338 -> 1735 s (+30%) | about 44,000 decodes on the critical path").

## SC-2

Confirmed from `sw/base/end.txt`, `sw/dec10ms/end.txt`: 1338 / 1270 / 53.71 / 14.39 against 1735 / 1638 / 76.84 /
19.17; surfaceRound 0.00101 s in both. Arithmetic: 397 / 9 ms = 44,111; 368 / 9 ms / 2047 = 19.98; 7,808 d and
10,125 d; elasticities 0.033, 0.113, 0.254. `tb5_waterfall.txt:7` "lookup node cycles 20 (3 Toffoli layers + 17
sequential Clifford/measurement surgeries)" and its line 2 "1338 s" confirm tb5 is this generation.

Corrections:

1. The "affine by construction" argument cites `compiler/_scratch/pbc/tree/lib/rules2.ml`, which is the source of
   the later `qecsys_pbc*` binaries, not of `qecsys_cx14`. The cited lines do say what the reader says
   (`Lit c.m.decoder_latency_ns` added per decode), but the source of cx14 was not checked.
2. The clock takes maxima over concurrent branches, so T(L) is convex piecewise linear, not necessarily affine.
   Two points give the secant slope 44,100 between 1 ms and 10 ms. The slope at 1 ms can be smaller and the slope
   at 10 ms larger. "T = 1294 s + 44,100 L" and the point elasticities 0.033 and 0.254 are a two-point fit, i.e.
   MODEL level; only the arc value 0.113 and the two spans are COMPILED.
3. Attribution. The missing parameter is the author's: the paper has zero occurrences of "reaction" and its only
   decoder text is the offline BP-LSD description (main.tex:547). But the size of the response is ours: 44,100
   waits = 20 surgery cycles per lookup vertex, of which 17 are sequential Clifford/measurement surgeries that
   later passes removed (GAP_LEDGER.md: "lookup node 20 -> 9 surgery cycles"). Split: AUTHOR for the omission,
   OURS for the count.
4. The schedule was later declared inadmissible (SC-1), so this is a compiled number for an invalid schedule.

## SC-3

Confirmed from `sw/route100us/end.txt`: 1348 / 1279 / 53.85 / 14.41, round unchanged at 0.00101 s. The audited
`surfaceRound.sysprog` has ops request_ancilla 3,822, H 1,911, CNOT 38,220, measure 3,822, release 3,822 and no
route or decode. `MachineSpectable.md` does list `transport_ns` as a missing field ("the term that governs CainXu
and has no field"). The paper quote at main.tex:177 is verbatim.

Additions: the 101,000 serial routes belong to a flag set without `MERGE_ROUTE_ONCE`, so they are per-round routes
of a schedule the VM refuses; GAP_LEDGER_v2.md:40 describes them as "surgeries route once per merge", which does
not match 2.3 routes per cycle. The audited round gadget I inspected is the pk20 artifact; for the base run the
evidence is only that the round span did not move.

## SC-4

Confirmed: `CainXu2026.vm.json` decode_syndrome 366,828, decoded rounds 8,823,786 (ratio 24.05), runtime bound
186,888,087,444 ns; `te/sw_pk20_m1234.out` "compile exit=0 secs=5099".

Correction: the upper bound 7,400 = 186.9 / (24 x 1.01 ms + 1 ms) uses the plain round, while the reader's own
section 2 says pk20 rounds are 1.32-1.5 ms (GAP_LEDGER.md:49 "round period 1.09 -> 1.32 ms"). With 1.32 ms the same
formula gives 5,720. The lower bound 6,200 just reuses the old kernel's elasticity. So the bracket is roughly
5,700-7,400 waits, T(10 ms) about 238-254 s (1.27-1.36x). I did not confirm the pk20 round period from the
artifact. All of it remains MODEL; the 366,828 decodes are an all-taken total and say nothing about how many are
serial. "37-45% of the paper's 16.62 s" inherits the same uncertainty.

## SC-5

Timeline re-extracted from `CainXu2026Kernel.sysprog/surfaceRound.sysprog` (header "spans 1010000 ns"):
request_ancilla x3822 at 0; H x1911 at 100,000; CNOT at 110,000, 130,000, ..., 590,000 (25 layers, 38,220 total,
widest 2,730 at 230,000); measure from 310,000 to 610,000; release from 710,000 to 1,010,000. R = 100 + 10 + 500 +
400 = 1,010 us. Shares 0.495 / 0.396 / 0.099 / 0.010. LP24 `input.machine` is 25/50/550/250 us, so 2,075 us.
Paper quotes at :213 and :226 are verbatim.

Correction (attribution): the 25 layers are our colouring, not a property of the code. In the same gadget every
ancilla has degree 10; data qubits have degree 6 (4,459 qubits) or 14 (819 qubits). Any schedule needs at least
14 layers; whether 14 is reachable with the X/Z ordering constraints is not established. At 14 layers and our
400/100/10 us split, the 1 ms cycle leaves 35 us per layer instead of 20 us. So "the paper's 1 ms needs about
20 us per CNOT layer" is true for our schedule only: the missing layer count and transport time are the author's
omission, the factor between 14 and 25 layers is ours. The "about 1.4 ms" sequential-basis round is the reader's
speculation, not derived from any artifact. The :213 sentence is in the space-cost paragraph for the
space-efficient and balanced architectures.

## SC-6

Confirmed. The machine block has 16 fields; only decoder_latency_ns and route_latency_ns have a compiled pair.
`te/sensitivity_model.out` baseline line: "round 0.92 ms, tau_s 12.3 ms, 47.4 s per lookup-add = 2.85x claim";
thresholds 5.81e3 ns, 3.25e6 ns, 3.9e4 gates, 76.7 bits/us; P = 100 gives 5.9x. GAP_LEDGER.md:140-150 quotes
these. I checked that R2 has no bandwidth term in the clock for this machine: `rules2.ml:1179-1187` adds an input
time only when an optional `decoder_bandwidth` is present, and the machine has none.

## SC-7

Confirmed. `rules2.ml:1864-1865` reads `FORMALRV_MAGIC_BATCH` and `FORMALRV_MAGIC_BATCH_NS`; `:4493-4496` ticks
`l*k/p` then requests with `magic_state_latency_ns`. `VM_STATUS.md:72-74` verbatim. In `qclaGLevel.sysprog` the
literal 240000000 occurs 14,705 times on 9,775 lines. `MAGIC_P` / `MAGIC_NS` appear only as defaults in sweep.sh
and sweep2.sh. `te/ta2`, `te/tb1` headers have magic_state_latency_ns 240000000; `te/tb5` has 1000. Paper :763 and
:780 verbatim. 21,743 x 240 / 1160 ms = 4.50 s is the sum over all CCZ as if every wait were serial, so it is an
upper bound on the factory share (2.4%).

## SC-8

Confirmed, and the "unconfirmed" part is now confirmed from source. `resource_vm.ml:63`:
`rate line count duration = ceil (1000*count / duration)`. Lines 3170-3174: classical demand = rate(traffic bits,
duration), ancilla demand = rate(qubits, duration) for request_ancilla, routing demand = rate(qubits, duration)
for route. One measure (1 bit, 400,000 ns) and one request_ancilla (1 qubit, 100,000 ns) each round up to 1 unit;
one route (1 qubit, 1,000 ns) is exactly 1 qubit/us. So 53.29 M ancilla and 53.94 M classical units are rounding
artifacts (true rates about 0.53 M qubits/us and at most 0.135 M bits/us from measures), and 1,437,240 routing is
a real 1.44x excess over the declared 1e6 on the all-taken envelope. vm.json: status LOCATION_COUNT_ONLY,
"count_only: capacity and budget checks skipped", full_resource_validation false, peak 72,582,860. 72.58 M /
102,000 = 712. Caveat on that ratio: the VM figure is a per-kernel all-taken envelope on a machine with unlimited
qubits; it is not a like-for-like atom count.

## SC-9

Confirmed. Quotes at :177, :228, :230, :520, :776, :780 are verbatim. The paper gives no gate, measure, reset,
transport, reaction or bandwidth number for this point. `workspace_qubits: 257` has no provenance in
MachineSpectable.md, docs/design or the te notes (the only "257" hit is unrelated). Addition: MachineSpectable.md
(around lines 833-851) writes the repo's own proposed machine for the 97-day point as qubits 102000, factories 5,
max_parallel_gates 1160, decoders 1160, 25/50/550/250 us, route 1 ms, magic 120 ms. The audited machine differs
in every one of those fields and was never compiled in that form.

## SC-10

Confirmed: `sw/g33_b/end.txt` 462.3 / 434.5 / 14.99 (adder 12.52 per GAP_LEDGER); `sw/g35_bser/end.txt` 6792,
adder 5994. 6792 / 462.3 = 14.69. GAP_LEDGER.md:152-165 has the table and the sentence "This is an upper bound
for 'no high-rate surgery'". Paper :766 verbatim; :755 adds "Our goal is not to specify concrete circuits or
instruction sets", so this is a stated assumption, not a hidden one. The 14.7x is the cost of our fully serial
fallback; attribution: assumption AUTHOR, magnitude bounded above by OURS.

## SC-11

Confirmed. README table: LP24 1 round 3,828,147,000 ns, 24 rounds 91,852,528,000 ns, peak 8,147. AUDIT.json:
RESOURCE_VALIDATED, full_resource_validation true, allocation_lifetimes checked_compositionally. I read the
component stage `LP24/extraction.sysprog/`: per round gadget 3,822 `route` ops at 275,000, 1,275,000, 2,275,000,
... ns, i.e. one 1 ms route per check in sequence, CNOTs 50 us apart inside each check. The reader's inference is
right. Surface7 input/one/two machines share one md5; LP24 and BB18 input.machine share another.

## Missed by the reader

1. Second invalidity ground of the old kernel (no MERGE_ROUTE_ONCE), above.
2. Layer lower bound 14 against our 25 (SC-5), which moves part of the gate2q exposure to OURS.
3. The repo's own proposed time-efficient machine (MachineSpectable.md) is tighter than the audited one in every
   capacity and time field; no run uses it.
4. Other compiled Cain-Xu runs exist outside te/sw: `cainxu-sys-20260926/run1..run14` under `cx.machine` with
   factories 10 and magic latency 120 ms (full fused program, qecsys_cx5). run10/run12 end in VM errors
   (TABLE_BOUNDS, GADGET_BUDGET), run13's VM timed out. They are not sensitivity pairs, but the inventory of
   "all compiled runs" is not complete without them.
5. Route bandwidth: under the VM rule a 100 us route would reserve ceil(1000/100000) = 1 unit per route, the same
   as a 1 us route, so the VM's routing-bandwidth demand is insensitive to route latency above 1 us. A capacity
   sweep of that field would be distorted by the ceiling.
6. A 100x change in a field that enters through a max can hide a kink; neither point was repeated at a third
   value, so linearity is untested for both fields.
