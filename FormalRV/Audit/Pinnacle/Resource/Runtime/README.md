# Pinnacle: layer runtimes as longest paths, and success row by row

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take). How to set these up: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The point is our assumed one ([`../Inputs/Assumed/`](../Inputs/Assumed/)): the paper's p = 10⁻⁴ architecture with the d = 16 GB code `[[254,14,16]]`, s = 2, f = 29, ℓ = 20, w1 = 7, w3 = 3, w4 = 5, ρ = 1. The paper prints no runtime or shot count at this point. Its "paper" figures below are its own formulas evaluated here. `HierarchicalRuntime.lean` reads the files and pins the assumptions, the written bounds and their exact gaps (the layer bounds are not established after the planner fix, below). Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/). The paper's success model is [`Pinnacle.success`](Pinnacle.success).

## Toffolis, as the paper counts them

The paper takes each Toffoli as four T gates and one logical measurement (Jones; main.tex:934, Table subroutines). An AND uncomputed by measurement costs one more measurement and no T. The stages follow it:

- `.prog`: each Toffoli is priced at 4/(1 − p_r) + 1 = 5.08 logical cycles of 18 µs (`jones_toffoli`, p_r = 0.02 at p = 10⁻⁴, main.tex:581). A measurement-based uncompute has no Toffoli.
- `.qppm` (root, `prepare_mapped_qppm --jones`): every Toffoli is the four-T `jonesFourT` gadget.
- `.qec` (root, `prepare_qec`, `PinnacleGB254 [[254,14,16]]` memory, processing and ancilla blocks): no CCZ-type requests, four T states per Toffoli. A recompile adding Gidney2025's general QEC passes (`fuse-fanout`, `fuse-cx-pair`, `dead-port-read`, `stream-z`, `family-extents`, `gadget-read`, `reset-read`, `merge-phase`) did not finish in 4 hours (peak 4.8 GB), so the installed QEC is the one without them.

## The runtime table

| Row | Runtime | Status |
|---|---:|---|
| Paper's formula per shot: t = t_l 𝒯 | 54.079 h | 𝒯 = (2/(3·0.98) + 1/3)·10,670,673,360 logical cycles of 18 µs (main.tex:897-910) |
| `.prog` | 47.203 h (169,930,008,879,429 ns, the ceiling of 1,189,510,062,156,000/7) | checked after the planner fix with `walk wide-parities` (`Pinnacle.prog.json`, 1,866,410,344 Toffolis covered): unchanged by the fix |
| `.qppm` | 675.471 h (2,431,697,345,630,000 ns) | checked after the planner fix with `walk marks`, `wide-parities` and `free-table-indices` (`Pinnacle.qppm.json`): ×14.31 the program row; 675.408 h before the fix |
| `.qec` | 703.039 h (2,530,939,017,844,000 ns) | checked after the planner fix with the same options (`Pinnacle.qec.json`): ×1.041 the PPM row; 689.901 h before it |
| System `D_sys` | 3.69 years (116,377,453,281,404,243 ns) | VM-validated in strict mode on the machine of the seven-audit standard (`Pinnacle.system.json`): ×45.98 the QEC row |

**The planner of 17 November 2026.** The rows checked before the planner's fix of 17 November 2026 ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits": a cut of a stage into units could drop a dependency) may be below their stages' longest paths. With the corrected planner a wide parity (the tail phase-up's parities over P·D = 958,720 records) stopped the prime loop from being relocated, so every prime's cells were named apart and the planning exceeded the 24 GB machine of 3–4 December 2026. Since 4 December such a parity reads `Program_all`, whose marks join those of the relocated loops' cells, and the loops stay relocated. The three layer rows were computed again with it on 4 December 2026 (`--hrs both`, then `--hrs pin`, `FORMALRV_HRS_PLAN_CACHE=0`, `OCAMLRUNPARAM=o=40`; `export_hierarchy` built from e6a83c743): PPM 1,411 CPU-s and 1.1 GB (+0.009%), QEC 17,038 CPU-s, 3,079,184 unit instances, about 13 GB (+1.9%). The program row needs `walk wide-parities`, which the prog layer has had since 4 December (without it the program layer names each of those parities' records); with it the check took 15 CPU-s (`export_hierarchy` built from 12f0136f0) and gives the value of before the fix exactly. Its exact value, 1,189,510,062,156,000/7 ns, is not a whole number of ns, so `--hrs pin` refuses it and the written bound stays its ceiling. The System row, a VM verdict, does not use the planner and stands. The explanations and the success rows below were measured on the rows before the fix (PPM +0.009% and QEC +1.9% since).

### Why the program row is what it is

**Program, ×0.873 of the paper's formula.** Three causes, each measured:

- **Cycles per Toffoli, ×0.836.** The paper charges each Toffoli 6.08 logical cycles: four T at the reject rate, its measurement, and the measurement of its uncompute. The prog layer charges 5.08: a measurement-based uncompute is a free measurement here.
- **More Toffolis, ×1.049.** The census holds 1,866,410,344 Toffolis. The paper's τ/4 is 1,778,445,560 at this point: a bound from logical cycles (2/3 of them). Its T-count column (Table subroutines, T = 4 × Toffolis) gives 1,757,962,223. Against that column the census is 6.2% higher, and every family is higher. The split comes from timing each macro as its own service; a nested call counts with its innermost timed macro:

  | Family | Census | Paper (T column / 4) | Ratio |
  |---|---:|---:|---:|
  | Lookups (`pplCompactLookup`) | 1,360,219,160 | 1,298,891,040 | 1.047 |
  | Additions and comparisons (`gidneyAddNoCarry`, `gidneyCompare`) | 488,570,309 | 456,659,403 | 1.070 |
  | Power products / phase-ups (`powerProduct`) | 17,620,875 | 2,411,780 | 7.31 |

  Per prime that is +2,047 lookup Toffolis (exactly), +1,065 addition Toffolis and +508 in power products. Which calls carry the lookup excess is not yet traced; the paper prices a lookup of w address bits at 2^w − w − 1 Toffolis.
- **Overlap, ×0.995.** Independent Toffolis overlap: 47.203 h against 1,866,410,344 × 5.08 × 18 µs = 47.422 h.

### Why the PPM row is what it is

**PPM, ×14.31 the program row: the Cliffords the program left free are measured here.**

- **Per Toffoli.** The path holds 1.303 ms per Toffoli, 72.4 logical cycles of 18 µs. The program row holds 5.08, nearly without overlap (×0.995).
- **What the stage measures.** Each Clifford quarter rotation is a `|Y+>` preparation, a joint measurement and a single measurement (the first loops of `main`). Per Toffoli the stage has:
  - 116.1 joint and 119.4 single measurements and 113.1 `|Y+>` preparations;
  - four T states: 7,465,641,376 = 4 × 1,866,410,344, exactly;
  - in all, 2,849 rotation T steps.

  The paper's formula counts logical cycles for T injections and measurements only (𝒯 above).
- **Not one busy wire.** The busiest wires are the low bits of `pnB`: qubit 2162 is busy 118.3 h, 17.5% of the path (`--hrs busy`). The path crosses wires through Pauli-frame and record dependencies.
- **How the walk finishes.** Three opt-in `walk` options (its `.runtime`), each of which only adds dependencies or leaves a count unchanged:
  - `marks`: as for Beverland, the Jones helpers write their corrections after their last measurement, so the record marks join the wires as the lagging-wire reference.
  - `wide-parities`: the tail phase-up (`pnTailPhase`) decides each of its 293 × 128 = 37,504 table phases from a parity of P·D = 29,960 × 32 = 958,720 accumulator records, measured during the prime loop. Such a parity reads all program records at once (`Program_all`): it waits for the latest program-record write, and every later program-record write waits for it. Read one record at a time, planning needed about 14.6 hours (180 CPU-seconds per window of 128 parities).
  - `free-table-indices`: the census is the independent count the scheduled states are checked against. With this option it keys no index into the unavailable table `Pmod`, so the prime loop is counted once and multiplied. Keyed, the same count took more than 50 minutes; the PPM walk then waited on it after it had itself finished.
- **The walk.** 490,676 unit applications on 525 certificates; the prime loop's 29,958 later trips are skipped as one recurring period. The walk takes 5 CPU-seconds; planning takes about 570.

### Why the QEC row is what it is

**QEC, ×1.041 the PPM row: the same steps, ordered per 14-qubit block.**

- **The same steps at the same prices.** The QEC holds 439,558,946,770 merge and extract events: the PPM's 439,558,943,921 measurements (216,776,272,502 joint, 222,782,671,419 single) and its 2,849 rotation T steps. It requests 7,465,644,225 magic states, four per Toffoli plus the rotation steps, as the PPM does. A merge takes d_t = 18 rounds of 1 µs, the PPM's 18-µs measurement; a decode takes 10 µs, the PPM's reaction.
- **One cheaper price.** A T state takes 18 µs from the start of its production. The PPM charges 18/0.98 µs, the magic engine's rejections in expectation; at the QEC layer rejections are a System assumption. On its own this would shorten a T-bound path by 2%.
- **Coarser wires.** A QEC wire is a `PinnacleGB254 [[254,14,16]]` block holding 14 logical qubits. The PPM's 2,193 qubit wires become 169 block wires, and a block's merges run one after another. Steps the PPM overlaps on two qubits of one block are ordered here. The busiest block is busy 374.7 h, 54.3% of the path, against 17.5% for the busiest PPM qubit (`--hrs busy`). This is the paper's own limit of one measurement per logical cycle per processing unit (main.tex:315), which the PPM layer leaves to the System.
- **Net.** The serialization outweighs the cheaper T states: +4.1% (+2.1% before the planner fix). The two effects are not separated by a counterfactual run.
- **The walk.** Planning extracts 943,360 unit instances of 565 forms in 13,150 CPU-seconds. Two tool changes made this possible: native GB surgery in the extractor (b108ac19), and unit keys hashed in full (6f9ecc90), which removed a quadratic slowdown from hash collisions. The walk then computes 4,867,466 unit applications, 4,866,718 of them memo hits, on 454 certificates in 23 CPU-seconds. The `walk` options are the PPM row's.

### Why the System row is what it is

**System, ×45.98 the QEC row: every round at System durations, serialized on the lookups.**

- **The prime loop.** 99.996% of `D_sys` is `pnAllPrimes`: P = 29,960 primes, one after another, 1.079 h each (`pnPrimeStep`, 3,884,263,078,956 ns). At the QEC row a prime takes 82.9 s. The tail phase-up `pnTailPhase` adds 0.888 h once.
- **The window lookups.** 77% of a prime step is `pnLoop1`: W1 = 293 windows of 10.23 s. In a window each of the 127 entries writes D = 32 table bits. Each bit has a fixed slot of 1.29 ms, set or not, serialized on the lookup's control: three surgery sequences (16 rounds each of the block, of a logical-ancilla patch and of the merged code) and a reaction. Each entry also spends 32.85 ms decoding its address. That makes 127 × (32 × 1.29 ms + 32.85 ms) = 9.41 s of the 10.23 s.
- **Rounds.** A `PinnacleGB254` round is 4,997 ns in the listing, a surgery round 7,247 ns (`SeedX0_port`), against the paper's 1 µs code cycle at the QEC layer. The background maintenance holds 127 gates of a block at once, half the board's 254 per block, so a round's 254 weight-6 checks run in 14 layers of at most 21.
- **The machine.** The machine of the seven-audit standard ([Inputs/Standard](../Inputs/Standard/README.md)) on the assumed point ([Inputs/Assumed](../Inputs/Assumed/README.md)). The background maintenance of the 158 GB254 blocks holds one decoder, 84 bits/µs, 1,470 qubits/µs of routing and 1,016 qubits/µs of resets per block. With the computation's own 8 decoders, 23,968,277 bits/µs (the tail phase-up reads parities of 958,720 records in one 40 ns frame step), 6,050 and 5,308 qubits/µs, the VM reserves 166 decoders, 23,981,549 bits/µs, 238,310 qubits/µs of routing and 165,836 of resets, within the machine's 166, 23,984,930, 239,000 and 207,295. The routing capacity is the program's peak: the board's 84,136 qubits/µs was refused.
- **Precision.** P6 ran with the opt-in `reuse-instances` (QEC_TO_SYS_PASSES.md F85, owner OK of 23 October 2026): quantified instances are derived once per outermost scope, sound and possibly less tight.
- **The VM run.** Strict mode (`--require-specs`); `pnLoop1`'s address bits read `2^i` under a 7-trip loop, which the VM cuts to exact trips by default (75c58b9f), `FORMALRV_VM_PARTITION_FACTOR=8` (448b56c2), `FORMALRV_VM_STRUCTURE_LIMIT=500000000`, `FORMALRV_VM_CACHE_LIMIT=256`, `OCAMLRUNPARAM=b,o=20` and the opt-in `FORMALRV_VM_CM_EXPORT_HULL=4096` (classical-memory figures hulled; 21 parity families bounded by intervals; the verdict does not depend on them). RESOURCE_VALIDATED on VM 0a2ebfcc: peak 83,596 qubits of 84,000, exit 0, 3.9 GB, 12,864 cpu-s. The walk takes `pnPrimeStep` parametrically, then exactly at the prime loop's index, cuts `pnLoop1`'s 127-entry loops to single trips and walks `pnReverseRound` once per trip of its 5-trip loop.

## Success probability, row by row

`export_hierarchy.exe --expected-attempts . <out.json> FormalRV/Audit/Pinnacle/Resource/Runtime/Pinnacle`.

**No source success is proved for this program at this point.** The rows below the paper's model are
*conditional* on the paper's own sample factor, taken from Gidney 2025: 0.99 (1 − 2 N_RSA √((s+2)/(2^(f+1) s w1))) = 0.92385 at s = 2, f = 29, w1 = 7.

**The paper's model at our point** ([`Pinnacle.success`](Pinnacle.success); the paper prints no σ at any point):

- p_S = (1 − p_L)^(N𝒯) (1 − p_T)^τ, with:
  - N = 2,194 logical qubits for 𝒯 = 1.08·10¹⁰ logical cycles at p_L = 10⁻¹⁹ (Λ 2.4·10⁻⁶);
  - τ = 7.11·10⁹ T states at p_T = 10⁻¹¹ (Λ 0.0711).
- So p_S = 0.9313, and the success per shot is 0.99 × 0.93318 × p_S = 0.8604.
- σ = (s + 1)/0.8604 = 3.49 shots of 54.08 h each.

**Row by row** (per useful sample; the paper needs s + 1 = 3 of them). Each row changes one assumption of the row above:

| Row | Λ | Success | Expected attempts | Expected time |
|---|---:|---:|---:|---:|
| Paper's inputs as a stochastic-fault bound | 0.07114 | 0.86041 | 1.1622 | 62.85 h |
| + the paper's sample factor 0.92385 (not proved) | 0.07114 | 0.86041 | 1.1622 | 62.85 h |
| + synthesis error E = 6.4·10⁻⁸ | 0.07114 | 0.86041 | 1.1622 | 62.85 h |
| + the `.qppm`'s logical measurements and states | 0.07466 | 0.85739 | 1.1663 | 63.07 h |
| + idle over the full program's longest path | 0.07466 | 0.85739 | 1.1663 | 55.05 h |
| + idle over the PPM program's longest path | 0.07469 | 0.85736 | 1.1664 | 787.8 h |
| + idle over the QEC program's longest path | 0.07469 | 0.85736 | 1.1664 | 804.7 h |
| + idle over the System row | 0.07609 | 0.85616 | 1.1680 | 37,758 h (4.3 years) |

- **Synthesis.** Every synthesized rotation request has certified error at most 2·10⁻⁹ (`CliffordTSpec.ctEps_le`). The `.qppm` makes 32 requests, so E ≤ 6.4·10⁻⁸.
- **The `.qppm`'s locations.** They replace the paper's counted ones:
  - 6.51·10¹¹ logical measurements and `|Y+>` preparations at 10⁻¹⁹ (Λ 6.5·10⁻⁸);
  - 7,465,644,225 T states at 10⁻¹¹ (Λ 0.0747): four per Toffoli and 2,849 rotation steps, against the paper's τ = 7.11·10⁹ (Λ 0.0711).

  `--expected-attempts` reads these counts with `walk free-table-indices` (the `.qppm`'s `.runtime`) in 21 seconds; keyed, the same walk did not finish in 50 minutes.
- **Idle.** The register's block-rounds at 7/9·10⁻¹⁹ each are 2.68·10¹³ over the program row (Λ 2.1·10⁻⁶), 4.28·10¹⁴ over the PPM row (Λ 3.3·10⁻⁵) and 3.92·10¹⁴ over the QEC row (Λ 3.1·10⁻⁵). Success barely moves, so the expected time follows the runtime: 787.8 h at the PPM row, ×14.31 the program row's 55.05 h, and 804.7 h at the QEC row. Over the System row they are 1.84·10¹⁶ (Λ 1.4·10⁻³), and the expected time is 37,758 h (4.3 years).

