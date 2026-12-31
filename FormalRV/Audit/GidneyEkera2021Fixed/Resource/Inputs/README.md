# GidneyEkera2021Fixed: machine and parameter inputs

[Back to resource findings](../README.md)

The point of record ([PaperPoint](../Reports/PaperPoint/)) compiles [GE2021Fixed.qec](../../GE2021Fixed.qec/sources)
on `GE2021Fixed.machine` at `GE2021Fixed.inputs`. Neither file is tuned to the compiled schedule: the machine is
GE2021's own machine rule at a larger distance and a larger board, and the point is GE2021's
parameter list at other windows, with every derived field computed from the program's `requires`.

## `GE2021Fixed.machine`: GE2021's title machine, re-derived at `d = 31`

GE2021's title machine, `GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine` (the audit's
machine of record is this one with a 9.45 µs decode), is a
rule per surface-code tile (`GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md`,
section 3): a board of `198 × 62` tiles of `2(d+1)²` physical qubits, one decoder per tile, every
tile's syndrome round in flight (`d² − 1` gates), `2(d² − 1)` bits/µs of classical data and
`4(d² − 1)` qubits/µs of ancilla bandwidth per tile, six routing rows across the board, the
paper's 1 µs cycle split into 25/50/550/250 ns primitives, a 10 µs reaction, and the paper's factory
as a service (91 tiles, 130 for the `|AutoCCZ>` with its fix-up box, a CCZ time of `5·d` cycles).
That rule, written out, reproduces `paper_title.machine` byte for byte at `d = 27`. `GE2021Fixed.machine`
is the same rule with the times that depend on the distance scaled, and two inputs changed:

| Input | GE2021 title machine | GidneyEkera2021Fixed | Why |
|---|---|---|---|
| Code distance `d` | 27 | 31 | the subject of this study: idle error `0.1·(100p)^{(d+1)/2}` falls from `10⁻¹⁵` to `10⁻¹⁷` per block-round |
| Board | 198 × 62 = 12,276 tiles | 248 × 62 = 15,376 tiles | the program's eight runway pieces in parallel need the decoders and classical bandwidth of more tiles (below) |
| Factories | 28 | 36 | eight adder pieces hold four `|AutoCCZ>` requests each in flight |
| Decode latency | 10 µs | 15.136 µs | the paper's reaction at `d = 27`, scaled by `(31/27)³`: the syndrome volume of a `d`-round window at a fixed decoder speed (Skoric et al., arXiv:2209.08552; Higgott and Gidney, arXiv:2303.15933). Single-unit real-time decoders grow faster with `d`; linear growth (11.48 µs) is the optimistic bound of parallel hardware |
| Decoders per tile | 1 | 2 | a decoder unit runs at the paper distance's speed: at `d = 27` one decoder takes 10 µs for a 10-round job that arrives every 10.75 µs, and at 15.136 µs a tile needs two to keep pace (the compiler refuses one: maintenance alone needs 20,566 decoders) |

Everything else follows from the rule:

| Field | Value | Rule |
|---|---|---|
| `qubits` | 31,490,048 | 15,376 tiles × 2·32² |
| `decoders` | 30,752 | two per tile |
| `max_parallel_gates` | 14,760,960 | 960 per tile (`d² − 1`) |
| `classical_data_bandwidth` | 29,521,920 bits/µs | 1,920 per tile |
| `ancilla_bandwidth` | 59,043,840 qubits/µs | 3,840 per tile |
| `qubit_routing_bandwidth` | 3,047,424 qubits/µs | 6 rows × 248 tiles × 2,048 qubits |
| `decoder_bandwidth` | 960 bits/µs | one tile's syndrome per µs (GE2021: 728 = 27² − 1) |
| primitive times, route latency, frame update, window | 25/50/550/250 ns, 100 ns, 40 ns, 10 rounds | GE2021's, unchanged |
| `decoder_latency_ns` | 15,136 | `10 µs·(31/27)³`, rounded up |
| `magic_state_latency_ns` | 155,000 | GE2021's CCZ time `5·d` cycles at `d = 31` (135,000 at 27) |
| `spec factory_autoccz` | 266,240 workspace qubits, 8,649 output, 130 decoders | 130 tiles of 2,048 qubits; nine `d = 31` patches |
| `spec factory_ccz`, `spec factory` (`|T>`) | 186,368 workspace qubits, 2,883 and 961 output, 91 decoders | 91 tiles; three patches and one |

**The distance law is checked in Lean.** [`../Runtime/DistanceLaw.lean`](../Runtime/DistanceLaw.lean) reads
this machine, the machines of step 1 and steps 2 to 4b, and GE2021's title machine (`d₀ = 27`), and
proves of each machine of the study the rule of `FormalRV/QParamSpecSys/Machine/DistanceScaling.lean`
(`every_machine_scaled`): the decode `⌈t₀·(d/d₀)³⌉`, the decoder input `d² − 1` bits/µs, and every
factory, distilled in the data code, `t₀·d/d₀`. It also proves that the layer services charge these
times (`services_priced`) and that the rule refuses GE2021's own machine at `d = 31`
(`paper_times_refused`). CI elaborates the module directly, so an edited machine cannot pass on a
stale build.

**The factory at these distances.** GE2021's estimator (`anc/estimate_costs.py`) sets the factory's
level-2 distance to the data distance and its level-1 distance `d₁` separately. At `(d₁, d₂) =
(17, 31)` its `logical_factory_dimensions` is 13 × 7 tiles, as at GE2021's `(15, 27)`, and its
`compute_distillation_error` is `1.0188·10⁻¹²` per CCZ state, against `5.4323·10⁻¹¹` at `(15, 27)`.
The success bound charges `1.02·10⁻¹²` (`Semantic/Compilation/StochasticSuccess.factory_law`).

**Why this board.** (Measured with one decoder per tile and the 10 µs decode, before the latency was
scaled; the board's width is set by classical bandwidth, which the scaling leaves unchanged: on the
scaled machine step 4b reserves the same 29,359,255 bits/µs, [`Reports/Steps`](../Reports/Steps/README.md).) On the
title board at `d = 31` (198 columns, 25,141,248 qubits) the background maintenance of the program's
blocks takes one decoder and 1,920 bits/µs each, and the eight runway
pieces need about 4,600 more decoders and 9.6 M more bits/µs. The compiler's plan reserves
29,359,255 bits/µs of classical bandwidth with them in parallel, and the VM refuses it on a
240-column board (28,569,600). 248 columns is the smallest width whose classical bandwidth holds
that plan. The listing of record is compiled with `classical-headroom=952320`: the scheduler plans
within the 240-column board's classical capacity, the plan the VM was shown to need, and the VM
judges it on the 248-column machine.

## `GE2021Fixed.inputs`: GE2021's parameter list at the GidneyEkera2021Fixed point

GE2021's program reads its parameters from its point; `main.spec.prog`'s `requires` fixes every
derived one. GidneyEkera2021Fixed changes the four free ones:

| Parameter | GE2021 | GidneyEkera2021Fixed | Effect |
|---|---|---|---|
| `wExp`, `wMul` | 5, 5 | 3, 3 | a lookup of `2^6 = 64` entries instead of `1,024`; 1,414,000 lookup-additions instead of 506,616 |
| `gSep` | 1,024 | 256 | eight carry-runway pieces instead of two |
| `cm` | 38 | 44 | padding for the deviation of eight pieces: the requires' clause `4^(ehB+1)·2·numMults·(pieces·numWinMul + 2) ≤ 2^cm` holds at `ehB = 9`; the point uses `ehB = 8`, GE2021's |

Derived exactly as the `requires` states them: `pieceLen = gSep + cm = 300`, `tSize = 2^(wExp+wMul)
= 64`, `numMults = ⌈3029/3⌉ = 1010` (`numWin` equal), `numWinMul = ⌈vwWidth/wMul⌉ = 700` with
`vwWidth = 7·257 + 300 = 2,099`, and `recSlots = measLaChain + nA + ehL + regWidth = 2,996,271,437`.
The register bases are `ge2021Layout`'s with GE2021's execution-input convention (the adder's band
beside the address zone): `pBase = 0`, `wBase = regWidth = 2,408`, `outBase = 4,816`,
`addBase = outBase + bits + cm = 6,908`, `addrZone = outBase + regWidth = 7,224`,
`expWire = addrZone + zoneStride = 7,252`, `ctrl = 10,282`: 10,283 logical qubits.
The tables are declared by their bounds (`T = bound[90,496,000, 0, N − 1]`,
`Tbar = bound[1,482,685,431,808, 0, 255]`), as for GE2021; the rotation-synthesis tables are
GE2021's.

**The modulus.** `N`, `g`, `ehD` are the certified RSA-2048-shaped witness
`FormalRV/Shor/Witness/RSA2048.lean` (`N = p·q` with certified primes, `g = 5`), and `ehA = 2^1030`,
`ehR0 = 2^1006`, `ehB = 8` the Ekerå–Håstad numbers of GE2021's semantic point; `Ninv = N⁻¹ mod
2^(bits + cm)`, `gInv = g⁻¹ mod N`. These are the numbers `Semantic/Validation/PointRequires.lean`
proves the parsed `requires` at, one for one, so the point the VM judges is the point the Lean
theorems are about (GE2021's execution inputs use the RSA challenge modulus and its semantic witness
other register bases: its finding E8). The listing does not read the modulus's value beyond the
tables' bounds.
