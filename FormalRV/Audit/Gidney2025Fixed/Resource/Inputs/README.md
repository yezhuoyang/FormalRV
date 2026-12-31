# Gidney2025Fixed: machine and parameter inputs

[Back to the study](../../README.md)

The `s = 1` point compiles Gidney2025's logical stage, lowered at `d = 27` with the layout below, on
`Gidney2025Fixed.machine` at `Gidney2025Fixed.inputs`. Neither file is tuned to the compiled
schedule. The machine is the per-tile rule of Gidney2025's paper machine at the larger distance, on
a board large enough for the `s = 1` registers. The point is Gidney2025's parameter list at the
Ekerå–Håstad tradeoff `s = 1`, with every derived field computed from the program's `requires`.

| File | What it is | Made by |
|---|---|---|
| `Gidney2025Fixed.inputs` | the VM's execution inputs: the residue system (`P`, `Pmod`, `Pm1`), the record bases, the instance (`modN`, `baseH`, `ehLogD`), the table bounds and the synthesis tables | `compiler/analysis/residue_instance` (`gen_residue_instance`, OCaml), from Gidney2025's instance file `../../../Gidney2025/Resource/Inputs/Instance/rsa2048.inputs` |
| `Gidney2025Fixed.machine` | the machine | the rule below |
| `gidney2025fixed.layout` | the code families: cold 2D-yoked storage for the exponent, hot surface code for the rest | written for this point |
| `spec.args` | the `--specialize` scalars `prepare_qec` lowers the logical stage at | the point below |
| `yoked13_ws.qec/` | the cold code `YokedSurface2D_d13_w16_ws`, `[[48841, 194, 52]]` | `scripts/generators/make_yoked_code.py 13 16 --workspace` |
| `gidney2025fixed.point` | the parameter point `gen_residue_instance` reads (the scalars below) | written for this point |

## The parameter point

Gidney 2025 runs the Ekerå–Håstad algorithm at `s = 8` and needs nine useful samples. At `s = 1` one
run recovers the logarithm (GidneyEkera2021's single-shot event, proved for this program in
`../../Semantic/Validation/PointSuccess.lean`). The exponent registers grow accordingly:

| Field | Gidney2025 paper point | Gidney2025Fixed | Rule |
|---|---|---|---|
| `mx`, `my`, `m` | 1152, 128, 1280 | 2028, 1005, 3033 | `mx − my = 1023` (the Ekerå–Håstad `m`), `my = ℓ = 1005`; `6 ∣ mx`, so no loop-1 window straddles the two registers |
| `w1`, `W1` | 6, 214 | 6, 506 | `W1 = ⌈m / w1⌉` |
| `D`, `cl`, `ell` | 32, 21, 21 | 33, 21, 21 | `m < 2^(D − cl)`; primes below `2^21` |
| `f`, `maskBits`, `gradBits` | 33, 28, 32 | 35, 30, 32 | the masked-state distance `√(2·accDelta / 2^maskBits)` and the mask share `2^maskBits / (N >> 2013)` fit the `0.887` margin |
| `w3, W3a, W3b`, `w4, W4` | 3, 7, 7, 5, 5 | the same | unchanged |
| register bases | `dlogBase = 1280` … `top = 1695`: 415 hot logical qubits | `dlogBase = 3033` … `top = 3457`: 424 hot logical qubits | the program's layout clauses |
| `P` | 20,980 (21,696 until 2026-11-02) | 50,064 | the residue system below |
| `primeStride`, table offsets | 32,768; `offL3c = 13,696` | 65,536; `offL3c = 32,384` (`W1·2^w1`), `offL3b`, `offL3a`, `offL4` | each prime's loop-1, loop-3 and loop-4 tables in one stride |
| `cb`, `recBase`, `recTop`, `trunc`, `shT` | …; `N >> 2015`; 2015 | 4,249,297,913; 4,249,398,364; 4,251,250,732; `N >> 2013`; 2013 | the record layout the `requires` states |

**The residue system.** Fifty thousand and sixty-four primes in `(2^20, 2^21]`, each with a Lucas
certificate for its group generator, chosen largest first among the 71,107 that pass the checks,
leaving out the 1,500 that divide a window product, until `∏ p ≥ N^506` with 24 bits to spare and
the count is a multiple of 16 (`--multiple 16`, so that the prime-lane program's `K = 16` lanes
split the primes evenly; both programs run at this instance). A search over double swaps then
makes the modular deviation `2^35·|∏ p bmod N| < N`, the `requires` conjunct that bounds the
accumulator's deviation (`accDelta = 388,853`): the swap `−1,519,883 −1,398,781 +1,192,909
+1,125,013`. The OCaml tool is deterministic; its test (`residue_instance_cases`) checks its rules.
The installed instance is

    gen_residue_instance.exe point.txt ../../../Gidney2025/Resource/Inputs/Instance/rsa2048.inputs OUT \
      --multiple 16 --apply-swap 1519883 1398781 1192909 1125013

with `point.txt` the parameter point above (`top = 3457`; the search itself, without
`--apply-swap`, finds that swap in 2.7 hours). Its companion `emit_residue_lean` writes the Lean
witness `FormalRV/Shor/Witness/RSA2048ResidueL16` (certificates, distinctness, the window products'
coprimality, the discrete logarithms), which `../../Semantic/Validation/PointRequires.lean` uses to
prove the parsed `requires` at this point.

**Same instance as the Lean point.** `modN`, `baseH`, `ehLogD`, `trunc` and the 50,064 primes of
`Gidney2025Fixed.inputs` are the values of `Semantic/Validation/PointTables.lean`'s `params`
(`modN = p·q` of `FormalRV/Shor/Witness/RSA2048`, 2,048 bits; checked 2026-10-24).

## The machine

Gidney2025's paper machine is a rule per surface-code tile (`../../../Gidney2025/Resource/Inputs/Paper/README.md`).
`Gidney2025Fixed.machine` is that rule at `d = 27` on a 3.6 M-qubit board:

| Field | Value | Rule |
|---|---|---|
| `qubits` | 3,600,000 | ours: the board (2,295 tiles of `2(d+1)² = 1,568` qubits) |
| `max_parallel_gates` | 1,670,760 | `d² − 1 = 728` per tile |
| `classical_data_bandwidth` | 3,341,520 bits/µs | `2(d² − 1)` per tile |
| `ancilla_bandwidth` | 6,683,040 qubits/µs | `4(d² − 1)` per tile |
| `decoders` | 6,748 | two streaming decoders per patch (126 compute + 144 hot storage + one per cold logical qubit, 16 × 194, twice): a decoder unit runs at the paper distance's speed, and a decode here takes up to `12.598/10 < 2` times as long, so two units per patch keep the paper's throughput |
| `decoder_bandwidth`, latency model | 728 bits/µs; `12598 + 1000·n/728` ns | one patch's syndrome per round; the transfer plus a compute latency `10 µs·(27/25)³ = 12.598 µs`: the paper's 10 µs reaction at `d = 25`, scaled with the syndrome volume of a `d`-round window at a fixed decoder speed (Skoric et al., arXiv:2209.08552; Higgott and Gidney, arXiv:2303.15933). Real-time decoders measured on single units grow faster with `d`; linear growth (`10.8 µs`) is the optimistic bound of parallel hardware |
| `factories` | 12 | ours: twice the paper's six |
| `qubit_routing_bandwidth` | 1,000,000 qubits/µs | ours |
| primitives, route latency, frame update | 25/50/550/250 ns, 100 ns, 40 ns | the paper machine's |
| magic-state latency, CCZ and AutoCCZ factory latency | 162 µs | `6d` at `d = 27`: the paper's 150 rounds at `d = 25` are six lattice-surgery periods of `d` rounds (its CCZ period equals its lattice-surgery period, `150/6 = 25` µs), so they scale with the data distance |
| factory contracts | the paper machine's at `d = 27` tile sizes; the T factory's 23 µs unchanged (cultivation ends in its own `d = 15` code whatever the data distance, arXiv:2409.17595) | |
| maintenance | 16 yoked blocks, outer period 241,460,700 ns (5,252 inner rounds of 45,975 ns); 424 hot blocks | the program's blocks |

**The distance law is checked in Lean.** [`../Runtime/DistanceLaw.lean`](../Runtime/DistanceLaw.lean) reads
this machine, step 1's, the lane machine and Gidney2025's strict-point machine, which has the paper's times
(`Gidney2025/Resource/Inputs/Strict_q1054k_shares/local_q1054k.machine`, `d₀ = 25`), and proves of each
machine of the study the rule of `FormalRV/QParamSpecSys/Machine/DistanceScaling.lean`
(`every_machine_scaled`): the decode `⌈t₀·(d/d₀)³⌉`, the decoder input `d² − 1` bits/µs, the CCZ and
AutoCCZ factories `t₀·d/d₀`, the cultivated `|T>` factory unchanged. It also proves that the layer
services charge these times (`services_priced`) and that the rule refuses Gidney2025's own machine
at `d = 27` (`paper_times_refused`). CI elaborates the module directly, so an edited machine cannot
pass on a stale build.

**What the listing uses** (the VM's service reservations, strict mode): 12 of 12 factories, 3,735 of
6,748 decoders, 3,192,318 of 3,341,520 bits/µs, 396,450 of 1,000,000 qubits/µs of routing, 549,411 of
1,670,760 gates, and at most 2,287,136 qubits. The routing it reserves is also within the 439,040
qubits/µs the paper machine's routing rule (90 routing patches per 739 tiles) gives this board. The
listing is compiled with `classical-headroom=300000`: the scheduler plans 300,000 bits/µs below the
machine's classical bandwidth, because the root precheck finds the program's classical demand above
it otherwise.

## The prime-lane program's inputs

`Gidney2025FixedLanes.prog` runs at the same instance (the same 50,064 primes, `modN`, `baseH`,
`ehLogD`), with `K = 16` lanes of `Lp = 3,129` primes and each lane's registers of its own:

| File | What it is | Made by |
|---|---|---|
| `Gidney2025FixedLanes.inputs` | the lane program's execution inputs: the instance above with the lanes' record bases, record top and table bounds | `gen_residue_instance` with `gidney2025fixedlanes.point` and `--multiple 16 --lanes 16`, the swap above |
| `gidney2025fixedlanes.point` | the parameter point at the lanes' `top = 8164` | written for the lanes |
| `lanes.spec.args` | the `--specialize` scalars: the lanes' register bases (`accBase = 4713`, `bufBase = 4824` … `top = 8164`), `K = 16`, `dlogStride = 105`, `restStride = 208` | the lane program's layout clauses |
| `gidney2025fixedlanes.layout` | the same code families; the exponent streams into the lanes' buffer `[bufBase + 6, bufBase + 12)` | written for the lanes |
| `Gidney2025FixedLanes.machine` | the per-tile rule above on a 57.6 M-qubit board (36,734 tiles), with sixteen times this point's decoders (107,968, two per patch), factories (192) and routing (16,000,000 qubits/µs), the same distance-scaled times (a 12.598 µs decode, 162 µs CCZ and AutoCCZ factories), and maintenance for the lanes' 5,131 hot blocks. The lane program has no verdict, so its listing's figures are a projection of this machine | the rule above |

`residue_instance_cases` checks that both inputs files' scalars are the generator's formulas at
their points.

## The layout

    Cold YokedSurface2D_d13_w16_ws d=52 wires=[0, expBase + m) stream-to=Hot2[accBase - 6, accBase)
    Hot2 surface d=27 wires=[expBase + m, top)

The exponent (3,033 logical qubits) is stored in 16 blocks of the 2D-yoked surface code with inner
distance 13, `[[48841, 194, 52]]`, as Gidney 2025 stores it in `[[34969, 194, 44]]` blocks at inner
distance 11. Every exponent read streams the qubit into the six hot wires below `accBase`
(`--opt stream-z`).
