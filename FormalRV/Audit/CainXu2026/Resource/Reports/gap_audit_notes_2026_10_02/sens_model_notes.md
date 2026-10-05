# sens_model: machine-spec sensitivity of the Cain–Xu 2026 time-efficient gap (MODEL)

**Status of every number in this file: MODEL-level**, unless a row says COMPILED, VM or PAPER.
Nothing was compiled or replayed for this note. The model is calibrated to the compiled kernel
`FormalRV/Audit/CainXu2026/CainXu2026Kernel.sysprog` (run `te/sw/pk20_m1234`): 186.9 s per lookup-addition
(lookup 162.6 / unlookup 13.38 / adder 10.64), 1,091 d for 504,192 lookup-additions, 11.24× the paper's
16.62 s (97 d).

Files (all in the scratchpad `...\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\`):
- `sens_model.py` — the model (run: `python sens_model.py`, < 1 s, reads no file);
- `sens_model.out` — its full output (every table below is taken from it);
- `sens_model_timeline.py` — the read-only helper that compresses one gadget member file into a timeline;
- `sens_model_node_timeline.txt` — its output for `unaryQROMSegCoh.sysprog`.

Incident: a first helper that evaluated the whole call chain (it parsed the 87 MB `cxLaRunwayAt.sysprog`
member) grew to about 10 GB of memory. I stopped my own background task and deleted the script; free memory
was 29.8 GB afterwards. Nothing else was touched.

## 1. What the paper says about the machine (PAPER_TEXT)

| Statement | `Library/2603.28627/source/main.tex` |
|---|---|
| "Here we assume a 1 ms stabilizer measurement cycle. Although realizing this in practice may require technological development…" | :177 |
| "demonstrated speeds … bottlenecked by speeds of readout and motion, which can be 100 µs to several ms"; "Recent work … required several ms per stabilizer measurement cycle" | :177 |
| "we plot the number of days required … assuming 1 ms per cycle" | :226 |
| "Faster readout techniques can reduce measurement times from ∼1 ms to ∼1 µs" | :240 |
| "a time cost per distillation of 8×15 n_batch" | :763 |
| "Assuming each layer of parallel two-body PPMs can be implemented in parallel using, e.g. high-rate surgery, the total time cost of gate teleportation and fixups is therefore 3τ_s = 2d, where d is taken to be 20" | :766 |
| "For RSA we consider P=100 and P=1,160 for which we choose n_batch=2 … 67,000 … qubits (P=100) and 102,000 … qubits (P=1,160)" | :780 |
| "Our goal is not to specify concrete circuits or instruction sets, but to provide an approximate resource estimate" | :755 |

So the paper's 97 days depends on exactly two machine quantities: the cycle time (linearly) and P.
It has no gate, readout, reset, transport, decoder, reaction, frame-update or bandwidth parameter, and
no count of decoders or concurrent gates. Its runtime at P = 100 is only in Fig. 2b; I could not confirm a
number from the text.

## 2. How R2 turns the machine into the schedule (COMPILED, read from the listing)

Machine: `Resource/System/CainXu2026.machine` — gate1q 10 µs, gate2q 20 µs, measure 400 µs, reset 100 µs,
route 1 µs, decoder 1 ms, magic 1 µs, pauli-frame 1 µs, frame 1 µs, factories 1160; qubits, gates,
decoders 10¹²; the three bandwidths 10⁶ per µs.

Round periods, written in machine fields; each reproduces the listing's `every N ns` constant exactly:

| Round | Formula | Baseline | Where |
|---|---|---|---|
| memory round | reset + g1 + 25·g2 + meas | 1,010,000 | `surfaceRound.sysprog` (H at 100 µs, 25 CNOT layers 110–590 µs, readout to 1,010 µs) |
| plain merge, pipelined | memory + 4·g2 (tail reset + g1 + 7·g2 once) | 1,090,000 | `copyWindowTo`, adder |
| merge under `MERGE_IDLE` | memory + reset + g1 + 11·g2 | 1,340,000 | lookup node, unlookup |
| (same, smaller cat) | memory + reset + g1 + 10·g2 | 1,320,000 | `powerProductRelease` |
| three-product `mergebatch` | memory + reset + g1 + 20·g2 | 1,520,000 | adder Toffoli step |
| control fan (node, leaf) | 2·g1 + 2·route + reset + 34·g2 + meas | 1,202,000 | `unaryQROMSegCoh` |
| exit fan (node) | 2·g1 + 2·route + reset + 32·g2 + meas | 1,162,000 | `unaryQROMSegCoh` |
| leaf target fan | 2·g1 + 2·route + reset + 30·g2 + meas | 1,122,000 | `unaryQROMSegCoh` |

Composite spans, also exact (model − listing ≤ 1 ns):

| Unit | Content | Baseline ns |
|---|---|---|
| plain merge | 2 reset + g1 + route + 24 rounds + tail + 1 decode + 1 readout | 28,021,000 |
| lookup node, d ≥ 2 | entry (readout, reset, factory wait 240 ms/P, magic) + coupling group with idle maintenance ⌈group/memory round⌉ rounds + 1 decode + port readout + two exit groups (64.783 ms and 35.172 ms) | 135,408,896 |
| lookup leaf | control fan + target fan + 3 decodes + 4 readouts + 2·W frame updates | 64,605,000 |
| adder Toffoli step | plain merge + `mergebatch` + 2 decodes + 2 readouts (+ factory wait k·240 ms/P) | 66,243,000 |
| unlookup release step | 2 merges at 1.32 ms + 2 at 1.34 ms + 5 decodes + 5 readouts | 135,639,000 |

Counts: lookup = 1,024 leaves + 512 depth-1 nodes + 510 deeper nodes + root; adder = 86 steps (84 Toffoli
levels, 20,668 CCZ); unlookup = 50 release steps + 52 power-product steps. S(9) of the model's recursion was
checked against the listing's own closed form: 80,890,585,856 ns (the compiler's `end.txt`: 80.89 s).

Other rules read from the listing and `docs/design/QEC_TO_SYS_PASSES.md`:
- A decode is 1 `decoder_latency_ns` regardless of size. The node fan's decode adds an explicit input phase
  ⌈1000·1,193,464 bits / classical bandwidth⌉ = 1,193 ns.
- Maintenance decodes cover K = ⌊bandwidth × decoder latency / 3,822⌋ rounds per job (261,643 at baseline);
  K < 1 is refused.
- The factory wait is an amortised 240 ms / 1160 per CCZ, set by `FORMALRV_MAGIC_BATCH_NS`, not by a machine
  field (`te/sweep2.sh`). The model ties it to 240 memory rounds.

**Calibration error.** Structure reproduces 174.36 s of 186.89 s (93.3 %). The remaining 12.53 s (6.7 %:
15.037 ms per depth-1 node, the root's 0.82 s, the adder's Clifford layers 0.67 s, 3.08 s of the unlookup,
0.27 s of glue) is carried as plain-merge units, so it scales like an average surgery. The parts are matched
to the compiled values by construction (0 % at baseline). Away from baseline the only check available is
against two compiled points of an older kernel generation (tb5/tz1, 1,338 s; `te/sw/base`, `dec10ms`,
`route100us`):

| Compiled point (old kernel) | Compiled Δ | Structural rule | Error |
|---|---|---|---|
| decoder 1 → 10 ms | +397 s (1338 → 1735) | 1 decode per surgery on the critical path: +430 s | +8 % |
| route 1 → 100 µs | +10 s (1338 → 1348, known to 1 s) | 2 routes per surgery: +9.45 s | −5 % |

There is **no compiled sensitivity point for the current (pk19/pk20) kernel**. `te/sw/tq*` hold only a
machine file and a failed `end.txt`. So away from baseline I put the model's error at roughly ±10 %, and
larger wherever a ⌈·⌉ changes.

## 3. Latency fields, one at a time (capacities not binding, as compiled)

"Paper*" = the paper's 97 d rescaled by (memory round / 1.01 ms), i.e. the paper's own claim under the same
machine, since its only latency is the cycle. "Gap fixed" compares with the unscaled 16.62 s.

| Field | Baseline | Range and reason | Gap fixed across range | Gap vs paper* across range | Elasticity (ours) | Elasticity (paper*) | +10 % at | 2× at |
|---|---|---|---|---|---|---|---|---|
| `gate2q_ns` (gate layer incl. transport) | 20 µs | 0.2 µs (bare Rydberg CZ) – 500 µs (AOD move per layer) | 5.8 – 142 | 11.4 – 11.0 | 0.495 | 0.495 | 24.2 µs | 61.5 µs |
| `gate1q_ns` | 10 µs | 0.1 – 100 µs | 11.0 – 12.6 | 11.1 – 11.6 | 0.013 | 0.010 | 81 µs | 719 µs |
| `measure_ns` | 400 µs | 1 µs – 5 ms (main.tex:240, :177) | 7.7 – 52.2 | 12.7 – 9.4 | 0.318 | 0.396 | 529 µs | 1.67 ms |
| `reset_ns` | 100 µs | 1 µs – 5 ms (re-cooling / reload) | 10.1 – 65.8 | 11.2 – 11.25 | 0.102 | 0.100 | 204 µs | 1.12 ms |
| `route_latency_ns` | 1 µs | 0.1 µs – 1 ms (atom transport is 100 µs to ms) | 11.24 – 21.7 | same | 0.001 | 0 | 110 µs | 1.07 ms |
| `decoder_latency_ns` | 1 ms | 10 µs – 100 ms (BP-LSD ensemble, 100 iterations, n = 5,278; main.tex:547) | 10.6 – 78.2 | same | 0.062 | 0 | 2.69 ms | 17.6 ms |
| `magic_state_latency_ns` | 1 µs | 1 µs – 10 ms | 11.24 – 11.94 | same | 0.000 | 0 | 16 ms | 161 ms |
| `pauli_frame_update_ns` | 1 µs | 10 ns – 100 µs | 11.0 – 36.2 | same | 0.023 | 0 | 5.45 µs | 45.5 µs |
| `frame_update_ns` | 1 µs | 10 ns – 100 µs | 11.24 – 11.51 | same | 0.000 | 0 | 419 µs | 4.2 ms |
| factory batch (240 cycles; not a machine field) | 240 | 60 – 960 cycles | 11.0 – 12.1 | same (paper's own dependence not determinable) | 0.024 | not determinable | 1,237 | 10,210 |

Selected rows (seconds per lookup-addition, days for the modular exponentiation):

| Change | s | Ours days | Paper* days | Gap fixed | Gap vs paper* |
|---|---|---|---|---|---|
| baseline | 186.9 | 1,091 | 97 | 11.24 | 11.24 |
| gate layer 100 µs | 550.4 | 3,212 | 289 | 33.1 | 11.11 |
| gate layer 500 µs | 2,363 | 13,789 | 1,249 | 142 | 11.04 |
| readout 1 ms | 274.6 | 1,602 | 155 | 16.5 | 10.36 |
| readout 10 µs | 129.2 | 754 | 60 | 7.8 | 12.67 |
| reset 1 ms | 352.1 | 2,055 | 183 | 21.2 | 11.20 |
| route 100 µs | 203.4 | 1,187 | 97 | 12.2 | 12.23 |
| route 1 ms | 361.0 | 2,107 | 97 | 21.7 | 21.72 |
| decoder 10 ms | 287.3 | 1,676 | 97 | 17.3 | 17.28 |
| decoder 100 ms | 1,300 | 7,588 | 97 | 78.2 | 78.23 |
| pauli-frame 10 µs | 224.7 | 1,311 | 97 | 13.5 | 13.52 |

Reading:
- **Gate, readout and reset time move our time and the paper's together.** The ratio stays between 9.4 and
  12.7 over three orders of magnitude. They change the absolute runtime, not the gap.
- **Decoder latency, route latency and frame updates move only ours**, because the paper has no such term.
  These are where the gap ratio is machine-dependent.
- The 1 ms cycle itself is an assumption: with our round (one H, 25 two-qubit layers, readout, reset) it
  needs gate layer ≤ about 20 µs with 400 µs readout and 100 µs reset.
- Route latency: the current kernel is about ten times more sensitive than the old one (1 → 100 µs gives
  +8.8 % now, +0.75 % compiled on the tb5 kernel), because each fan round now contains two routes.
- `pauli_frame_update_ns`: each leaf issues 2·W = 4,096 updates one after another (`for j in [0, W) every
  2000`), 4.2 s of the 186.9 s. This is ours: the updates are independent and need not be sequential.

## 4. Factories P

| P | Ours s | Ours days | Gap fixed | Paper-rule days (model) | Gap vs paper rule |
|---|---|---|---|---|---|
| 1160 | 186.9 | 1,091 | 11.24 | 97 | 11.24 |
| 580 | 192.2 | 1,121 | 11.56 | 111 | 10.15 |
| 290 | 203.3 | 1,186 | 12.23 | 147 | 8.09 |
| 130 | 230.2 | 1,343 | 13.85 | 228 | 5.90 |
| 100 | 246.6 | 1,439 | 14.84 | 302 | 4.76 |
| 20 | 508.7 | 2,969 | 30.61 | 1,211 | 2.45 |

"Paper rule" is my reading of main.tex:770 (steps = Σ ⌈k/P⌉ over our 84 Toffoli levels, time ∝ steps). It
is not a number from the paper. Our time is weakly dependent on P (87 % of it is the serial lookup, which
uses one CCZ at a time); the paper's is strongly dependent, because it scales the whole circuit by the
adder's speed-up. The gap ratio therefore shrinks at small P for a reason unrelated to our compile.

## 5. Capacity fields

**VM demand (VM, count-only: capacities are not checked)**, `Resource/System/CainXu2026.vm.json`,
`service_reservations` and `peak_qubits_upper_bound`:

| Field | Declared in `.machine` | VM-reported demand | |
|---|---|---|---|
| `qubits` | 10¹² | 72,582,860 | |
| `max_parallel_gates` | 10¹² | 38,294,070 | |
| `decoders` | 10¹² | 6,983 | |
| `classical_data_bandwidth` | 10⁶ bits/µs | 53,937,426 | **exceeds the declared value ×53.9** |
| `ancilla_bandwidth` | 10⁶ qubits/µs | 53,290,146 | **exceeds ×53.3** |
| `qubit_routing_bandwidth` | 10⁶ qubits/µs | 1,437,240 | **exceeds ×1.44** |
| `factories` | 1160 | 1160 | |

The three bandwidth demands are above the machine's own declared capacities. The replay's status is
`LOCATION_COUNT_ONLY` ("capacity and budget checks skipped"), so this was not refused. The demands are
conservative envelopes, so I cannot say whether a capacity-checking replay would refuse (UNCONFIRMED), but
the kernel is not shown admissible on its own machine.

**Serialisation model (MODEL).** Two demand levels:
- the serial lookup's steady demand, my estimate from the listing (23 LP24 data and patch blocks plus a CCZ
  workspace): 250k qubits, 75k concurrent gates, 36 decoders, 98 bits/µs of syndrome stream, 1,152 ancilla
  qubits/µs, 105,560 routed qubits/µs. These are not VM-measured; treat them as good to a factor of 2;
- one parallel adder trip = VM peak / 1160: 62.4k qubits, 33.0k gates, 6.0 decoders, 46.5k bits/µs, 45.9k
  ancilla qubits/µs, 1,239 routed qubits/µs. This assumes the VM peak belongs to the adder's 1,160-wide
  layers, which I did not verify per gadget.

A capacity below the lookup demand stretches the latency it serves by demand/capacity. A capacity below
1,160 trips reduces the adder's parallelism (steps = Σ ⌈k/par⌉). 121,394 data qubits + 15,834 CCZ workspace
= 137,228 cannot be time-shared.

| Field (others unbounded) | Binding threshold (VM peak) | +10 % below | 2× below | No schedule below | Examples: gap fixed |
|---|---|---|---|---|---|
| `qubits` | 72.6 M | 4.3 M | 749k | 137,228 | 1 M → 18.0; 500k → 31.6; 250k → 137; 150k → 1,185; **102k → refused** |
| `max_parallel_gates` | 38.3 M | 2.15 M | 264k | — | 1 M → 13.9; 100k → 38.5; 51k → 117; 10k → 415 |
| `decoders` | 6,983 | 391 | 48 | — | 100 → 16.2; 36 → 27.5; 6 → 109; 1 → 204 |
| `classical_data_bandwidth` | 53.9 M bits/µs | 3.0 M | 372k | 3.8 bits/µs | 10⁶ (declared) → 15.0; 10⁵ → 52.2 |
| `qubit_routing_bandwidth` | 1.44 M qubits/µs | 80.5k | 9.9k | — | 10⁶ → 11.28; 10⁴ → 21.4; 10³ → 94.6 |
| `ancilla_bandwidth` | 53.3 M qubits/µs | 2.99 M | 368k | — | 10⁶ (declared) → 15.0; 10⁵ → 52.2; 10⁴ → 128 |

The paper's claim does not move with any of these fields (it states none of them), so for capacities the
gap ratio and the absolute runtime move together. Nearly all of the growth is the adder losing parallelism:
the lookup column stays at 162.6 s until the capacity falls below the lookup-level demand.

The classical and ancilla bandwidth rows rest on the weakest attribution (peak / 1160); the peak may come
from decode input reservations rather than the adder. Read them as "the compiled schedule assumes about
54 M per µs", not as a measured per-trip cost.

## 6. Joint scenarios

| Scenario | Round | Ours s | Ours days | Gap vs fixed 97 d | Paper* days | Gap vs paper* |
|---|---|---|---|---|---|---|
| (a) paper's stated machine: 1 ms cycle, P = 1160, nothing else; capacities unbounded (= compiled kernel) | 1.010 ms | 186.9 | 1,091 | 11.24 | 97 | 11.24 |
| (a2) same latencies, capacities as declared in `CainXu2026.machine` (10⁶ per µs bandwidths) | 1.010 ms | 249.8 | 1,458 | 15.03 | 97 | 15.03 |
| (b) pessimistic near-term: 100 µs gate layer, 1 ms readout, 500 µs reset, 100 µs route, 10 ms decoder | 4.010 ms | 831.6 | 4,853 | 50.0 | 385 | 12.60 |
| (c) optimistic: 5 µs gate layer, 1 µs 1q, 10 µs readout and reset, 100 µs decoder | 0.146 ms | 31.8 | 186 | 1.91 | 14 | 13.24 |
| (d1) capacity-faithful, 102k atoms, 51k parallel gates | — | **no schedule** | — | — | 97 | — |
| (d2) 140k atoms, other capacities unbounded | 1.010 ms | 90,510 | 528,179 | 5,445 | 97 | 5,445 |
| (d3) 250k atoms, 75k gates, 36 decoders, 10³ bits/µs, 10⁴ routing, 2×10³ ancilla | 1.010 ms | 24,330 | 141,981 | 1,464 | 97 | 1,464 |
| (d4) 1 M atoms, 500k gates, 200 decoders, 10⁵ per µs bandwidths | 1.010 ms | 867.5 | 5,062 | 52.2 | 97 | 52.2 |

- (a2) the adder keeps 21 of its 1,160 parallel trips (adder 10.6 → 73.6 s).
- (d1) our layout needs 137,228 qubits before any check ancilla, so it does not fit 102k atoms. Part of this
  is ours (M3 hosts one logical per LP24 block: 10 patch blocks, 52,780 qubits; 18,610 logical wires against
  the paper's 8,215) and part is the paper's accounting (one basis of stabiliser ancillas, γ = 2 surgery
  ancillas for an unconstructed joint surgery). I did not split it; the space dimension should.
- (d2)–(d4) are dominated by the adder running one or two trips at a time. In (d3) the lookup is still
  164.8 s; the adder is 24,150 s. These rows are the H4 assumption (parallel surgery in one block) seen
  through capacities, and they are the least reliable rows of this note.

## 7. Findings and ownership

| # | Finding | Owner | Evidence |
|---|---|---|---|
| 1 | Gate-layer, readout and reset times scale ours and the paper's alike; gap stays 9.4–12.7× across the whole range | NONE (not a gap driver) | MODEL |
| 2 | The paper has no reaction/decoder term; ours grows 10 % at 2.7 ms and doubles at 17.6 ms | AUTHOR | PAPER_TEXT + MODEL |
| 3 | Transport as a separate route latency: +8.8 % at 100 µs, ×1.93 at 1 ms; the paper folds motion into the 1 ms cycle | OPEN (author omits it; our 1 µs default is not physical; our fan rounds put 2 routes in every round) | MODEL |
| 4 | 4,096 sequential frame updates per leaf: 4.2 s; +10 % at 5.45 µs | OURS | COMPILED structure + MODEL |
| 5 | Idle maintenance rounds up to whole memory rounds plus a decode: the 31.46 ms coupling group costs 33.32 ms | OURS | COMPILED |
| 6 | VM demand exceeds the audited machine's declared bandwidths (×53.9, ×53.3, ×1.44); replay is count-only | OURS | VM |
| 7 | Capacity thresholds: gap grows 10 % below 4.3 M qubits / 2.1 M gates / 391 decoders; no schedule at 102k atoms | OPEN | MODEL |
| 8 | P: our time is nearly flat in P, the paper's is steep; the ratio falls to about 4.8 at P = 100 under my reading of the paper's rule | OPEN | MODEL |
| 9 | No compiled sensitivity point exists for the current kernel; the two that exist are for the 1,338 s generation | OURS | repo |
| 10 | The factory batch time is a compiler environment constant, not a machine field | OURS | `te/sweep2.sh` |

## 8. What would turn this model into evidence

- Recompile the pk20 kernel at three machines (decoder 10 ms; route 100 µs; gate layer 100 µs) to replace
  the ±10 % claim with compiled points. Each is one R2 run of the existing `.qec`.
- A capacity-checking VM replay on the declared machine, to confirm or clear finding 6.
- Per-gadget service demand from the VM, to replace the "peak / 1160" attribution in section 5.
