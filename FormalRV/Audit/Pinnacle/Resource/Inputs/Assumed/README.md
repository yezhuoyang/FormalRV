# Assumed parameter point and machine (chosen where the paper is silent)

[Inputs](../README.md) · [Hardware ledger](../Hardware/README.md) · [Validation](../../Reports/Validation.md)

By user decision of 19 October 2026, the audit does not ask the authors for
missing inputs. Pinnacle v2 ([arXiv 2602.11457v2](https://arxiv.org/html/2602.11457v2))
gives search ranges and rounded budgets (Table V) but no optimizing tuple, no
residue primes, no lookup tables and no machine services. Where the paper does
not fix a value, we choose one, keep it in this folder, separate from the
public [`Published.json`](../Hardware/Published.json), and report it as a gap.
Every result computed from these files is a result **at our assumed point**: it
is not a reproduction of the paper's rounded 53-kqubit, one-month entry at
physical error 1e-4.

The point is the paper's 1e-4 configuration, because the compiled QEC uses
`PinnacleGB254 [[254,14,16]]` for both banks ([layout](../PinnacleGB254.layout)).
Its parameters are the `params` line of [`Pinnacle.qppm`](../../../Pinnacle.qppm/sources),
constrained by the program's `requires` (carried as `qecEntryContract0` by
`prepare_qec --requires --entry-contract`).

## Why s = 2

The program contract fixes `D - ell` to the bit length of `m` and requires
`3*ell+4 ≤ 2*D`. For every s from 3 to 16 (m from 1,152 to 1,708) that forces
`ell = 18`, where the point needs at least 18,725 residue primes but only
10,749 primes of 18 bits exist. The paper's approximation
`2^(ell-1)/(ell·ln 2)` gives 10,505, and `Pinnacle.evaluate` in `pinnacle.ml`
rejects such a tuple. The first choice, s = 8 (m = 1280, P = 20,806), was
rejected for this reason: its residue primes cannot exist. s = 1 fails the
same test for every allowed `ell`. Only s = 2 with `ell = 20` meets both the
contract and the prime-capacity check: P = 29,960 against 38,635 primes of 20
bits (approximation: 37,819).

## `Assumed.inputs` (the parameter point)

| Name | Value | Kind | Source |
|---|---|---|---|
| `s` (not a parameter) | 2 | **chosen** | the only Ekerå–Håstad trade-off in the paper's range 1–16 whose tuple satisfies both the contract and the prime-capacity check (above) |
| `m`, `mx`, `my` | 2048, 1536, 512 | derived | Gidney's separate x/y register ceilings at s = 2: `mx = ⌈2048·3/4⌉`, `my = ⌈2048/4⌉` (`input_width` in `pinnacle.ml`); contract `mx + my = m` |
| `ell`, `D` | 20, 32 | derived | `2^(D-ell-1) ≤ m < 2^(D-ell)` gives `D - ell = 12`; `3*ell+4 ≤ 2*D` gives `ell ≤ 20`; capacity excludes 18 and 19 |
| `f` | 29 | **chosen** | the contract (`f + 3 ≤ D`, `24 ≤ f`) allows 24–29; the largest |
| `w1` | 7 | public | `w1 = k/2` for GB254 ([Hardware ledger](../Hardware/README.md)); the compiled QEC is specialized with `--specialize w1=7` and declares no `w1`. The contract allows it at this point |
| `w3` | 3 | **chosen** | the contract (`ell + 4*w3 ≤ D`) allows 2–3; Gidney2025's value and the equation witnesses' |
| `w4` | 5 | **chosen** | the contract allows 2–6; Gidney2025's value, also the fixed-parameter replay's ([AuthorModel.json](../../Reports/AuthorModel.json)) |
| `W1`, `W3a`, `W3b`, `W4` | 293, 7, 7, 4 | derived | contract ceilings `(m+w1-1)//w1`, `(ell+w3-1)//w3`, `(ell+w4-1)//w4` |
| `P` | 29,960 | **chosen** (paper formula) | the paper's approximate prime count `⌈n·m/(ell·w1)⌉`, the replay's primary rounding. The contract only needs `0 < P` |
| `modN`, `shT`, `trunc` | RSA-2048 `N`; 2019; 418,570,653 | public; derived; derived | `N` as in Beverland's `PublicKnown.inputs`; `shT = len N - f` (the Gidney2025 convention); `trunc = Mtrunc(modN, shT) = N >> 2019` (29 bits), the modulus the T4 table clause reduces by. Contract `2^maskBits ≤ trunc ≤ 2^f` |
| `maskBits` | 24 | **chosen** | `f - 5`, the margin of the Gidney2025 owner decision (28 at f = 33); masked share `2^24/trunc = 0.040` (Gidney2025: 0.056). The contract allows 1–28 |
| `gradBits` | 32 | **chosen** | `= D`, as in Gidney2025 (32 = D there); contract `gradBits ≤ D` |
| `pnAcc`, `pnD`, `pnR`, `pnA`, `pnB`, `pnTop` | 2048, 2077, 2109, 2129, 2161, 2194 | derived | contract equalities `pnAcc = m`, `pnD = pnAcc+f`, `pnR = pnD+D`, `pnA = pnR+ell`, `pnB = pnA+D`, `pnTop = pnB+D+1`. `pnTop - m = 146` is the paper's working width κ at this tuple |
| `pnStep`, `pnL2`, `pnL3`, `pnL4`, `pnU3`, `pnU2`, `pnPrime` | 3,968; 1,162,624; 1,289,600; 1,519,744; 1,535,616; 1,960,192; 2,087,168 | derived | contract record-layout formulas |
| `pnTail`, `pnRead`, `pnRecords` | 62,531,553,280; 62,533,878,560; 62,533,944,063 | derived | `P*pnPrime`, `pnTail+2*W1*pnStep+D`, and the readout records |
| `offL1`, `pnT3Forward`, `pnT3Inverse`, `pnT3Subtract`, `pnT3Initial`, `pnT4`; `primeStride` | 0, 37,504, 40,640, 46,912, 53,184, 53,248; 53,504 | **chosen (tight)** | the per-prime regions of `T` packed densely in declaration order, sizes `W1·2^w1` = 37,504, `W3a·W3b·2^(2w3)` = 3,136, 6,272, 6,272, `2^(2w3)` = 64 and `2·W4·2^w4` = 256; `primeStride` is their sum, the least stride that keeps the table clauses on disjoint indices. The contract states no inequality on them |
| `T` | `bound[1603017344,0,4294967295]` | derived bound | extent `P·primeStride + offL1 + W1·2^w1` (the tail lookup at prime index `P`); entries below `2^max(D, ell+1, f+1) = 2^32`. Contents bounded, not listed |
| `Pmod`, `Pm1` | `bound[29960,2,1048575]`, `bound[29960,1,1048574]` | derived bounds | contract `2 ≤ Pmod[i] < 2^ell`, `Pm1[i] = Pmod[i] - 1`. 38,635 primes of 20 bits exist, so a concrete list can be drawn from them; it is not listed here |
| `tSynth`, `synthAnc`, `synthBits` | GE2021's three rotation tables (as the Beverland point) | reused | the certified rotation words the compiler walks for the `gradBits` rotations, depths 1–32 |

The `params` names `cl`, `top`, `recTop`, `ehLogD`, `expBase`, `dlogBase`,
`accBase`, `resBase`, `helpBase`, `addrBase`, `ppBase`, `recBase`, `gradBase`,
`cb`, `offL3a`, `offL3b`, `offL3c`, `offL4`, `baseG`, `baseH`, `W` and
`wordStride` come from the imported Gidney2025 header and are unused by the
Pinnacle program body; they stay unbound. The tables `Gpr` and `DLW` are read
only by the source contract's table clauses, which the QEC does not carry; they
stay unbound too. The QEC's `params` line still declares those 22 names and no
`w1`, so a resource-VM run, which binds exactly the listing's parameters, must
resolve that first.

At this point, 100 of the 103 conjuncts of `qecEntryContract0`'s `requires`
hold and none fails (one-off calculation over the 20 October banked QEC,
quantifiers enumerated). The other three read `Pmod`/`Pm1` and are not decided
for a bounded table; `Pm1 = Pmod - 1` constrains the eventual concrete tables.
`check_qec_requires` did not finish within 20 minutes on the 54 MB QEC, so the
gadget-level `requires` at call sites, and the source's table clauses, remain
unchecked.

## `assumed_us_e4.machine` (the machine)

Since 14 November 2026 the System row is compiled on the machine of the seven-audit standard,
[`Standard/Pinnacle.machine`](../Standard/README.md), at this folder's point. This machine is the one of the
listing before and of the closure variants below.

The paper's fields are kept: the 1 µs code cycle, the 10-cycle reaction time,
the 1,807-qubit magic engine with its 18-cycle period, and the GB254 block
footprints (860 processing, 508 memory, 88-qubit memory port). The services the
paper does not fix are chosen by the recipe of the
[Beverland point](../../../../Beverland2022/Resource/Inputs/Assumed/README.md),
applied to Pinnacle's GB254 banks at this tuple (rho = 1): 147 memory blocks
(`⌈2048/14⌉`) and 11 processing blocks (`⌈146/14⌉`), the family sizes of the
compiled QEC, with 254 declared checks per block.

| Field | Value | Kind | Derivation |
|---|---:|---|---|
| `qubits` | 86,031 | derived | the paper's footprint equation (VI.2.2) at this tuple: 11 × 860 + 1,807 + 88 + 147 × 508. The paper's rounded 53k is for its unpublished tuple |
| `factories` | 1 | derived | one magic engine per processing unit, rho = 1 |
| `magic_state_latency_ns` | 18,000 ns | public | the engine's nominal 18-code-cycle period at 1 µs (V.2.2) |
| `gate1q_ns`, `gate2q_ns` | 100 ns, 100 ns | **chosen** | one GB254 round (six CNOT layers for weight-6 checks, one measurement, one reset) equals the paper's 1 µs code cycle: 6 × 100 + 200 + 200 = 1,000 ns, with the 1:1:2 gate/gate/measurement ratio of Beverland's ns model |
| `measure_ns` | 200 ns | **chosen** | same rule |
| `reset_ns` | 200 ns | **chosen** | equal to the measurement time, as in the Beverland point |
| `route_latency_ns` | 1,000 ns | **chosen** | one code cycle: the paper assumes its memory-shift SWAP layers fit within a cycle (IV.1.3) |
| `decoder_latency_ns` | 10,000 ns | **chosen** | the paper's 10-cycle reaction time (III.4); reaction also covers the measurement, so it bounds, but does not define, the decoder's share |
| `pauli_frame_update_ns` | 40 ns | **chosen** | the GE2021 audit's value, as in the Beverland point |
| `decoders` | 166 | **chosen, raised for the System row** | first chosen as one streaming decoder per GB254 block (147 + 11 = 158). The background maintenance of those 158 blocks holds all of them, and the computation's decodes hold 8 more at once (the entry contract's peak), so the System row is computed with 158 + 8 = 166 (gap 5) |
| `max_parallel_gates` | 40,132 | **chosen** | every check qubit in one gate of the densest layer (158 × 254) |
| `ancilla_bandwidth` | 207,295 qubits/µs | **chosen, raised for the System row** | first chosen as every check qubit reset within one 200 ns reset (200,660 qubits/µs). The background maintenance takes all of that (158 blocks × 1,270 qubits/µs), and the computation takes 6,635 more at once, so the System row is computed with 207,295 (gap 5) |
| `classical_data_bandwidth` | 23,984,930 bits/µs | **chosen, raised for the System row** | first chosen as every outcome sent within its 200 ns readout (200,660 bits/µs). The compiled System schedule holds 23,968,340 bits/µs in the tail phase-up `pnTailPhase` and so in the entry contract `qecEntryContract0` (gap 4), and the background maintenance adds 16,590 (158 blocks × 105 bits/µs), so the System row is computed with 23,984,930 |
| `qubit_routing_bandwidth` | 84,136 qubits/µs | **chosen** | every block's qubits (147 × 508 + 11 × 860) reconnected within one 1 µs route |
| `decoder_window_rounds` | 10 | **chosen** | the value the user chose for the GE2021 and Gidney2025 machines, kept by the Beverland point; it equals the paper's 10-cycle reaction window |

The `spec factory` contract (required by `request_magic`) keeps the paper's
engine: 1,807 workspace qubits and an 18 µs latency. Its other fields are
**chosen** by the same rules: an output of one 254-qubit GB254 block, the width
the compiled QEC requests (the paper instead delivers into a shared block
through bridges, which the factory interface does not describe); 904 gates
(half the engine's qubits taken as measure qubits, all in one layer, as in the
Beverland rule); 4 decoders (one per 508-qubit block footprint, rounded up);
4,520 bits/µs (those outcomes per 200 ns readout); and 254 qubits/µs of routing
(one output block per µs). No `spec factory_y` is declared, so the compiled
QEC's fresh `|Y+>` blocks are served by this same contract
(`Sysc_machine.factory_for`); the paper describes no `|Y+>` service.

The `spec inputs.maintenance@PinnacleGB254` line restates the one maintenance
input of the System listing, which the strict VM (`--require-specs`) requires
word for word: every live encoded-ancilla block is a `PinnacleGB254` block
(`logical_ancilla: 1`). The memory, processing and ancilla families share that
one code, so the block count is not an input. The compiler reads no value from
the line; the System listing is compiled against this file.

The file is in the canonical form `qec_sys_staged --canonical-machine` prints.
The 18 µs latency is the nominal period, not a deterministic delivery bound:
the paper's 2% rejection is stochastic.

## `Closure_premise/` (the paper's premises)

The assumed machine with the paper's undemonstrated measurements declared as premises (`spec premise.bridged_measure`, F19; `spec premise.in_block_measure`, F18), for the premise layer (`qec_sys_staged --opt premise=NAME`). A figure that uses one is conditional on it; no stored row reads it; see its [README](Closure_premise/README.md).

## Gaps found while choosing the point

1. **Residue size.** The paper's count `⌈n·m/(ell·w1)⌉` assumes primes of
   exactly `2^ell`. The 29,960 largest 20-bit primes multiply to about
   2^589,330, short of `N^W1` (about 2^599,960), the residue bound Gidney2025's
   contract states and Pinnacle's does not. Meeting it would take 30,512 such
   primes, which exist. P keeps the paper's formula.
2. **Published witnesses outside the contract.** The equation witnesses
   (ell = 19 or 20, f = 30, w3 = 3, with m = 1,152 or 1,162) and the
   Gidney2025 tuple (ell = 21, D = 32, f = 33) violate `f + 3 ≤ D`,
   `3*ell+4 ≤ 2*D` or `ell + 4*w3 ≤ D`.
3. **Footprint.** `qubits` is the paper's architecture at this tuple. The
   compiled QEC's logical-ancilla blocks lie outside that footprint; whether
   the schedule fits is for the System stage to decide.
4. **Classical bandwidth of the tail parities.** The tail phase-up decides
   each of its 293 × 128 table phases from a parity of P·D = 29,960 × 32 =
   958,720 accumulator records, read in one 40 ns Pauli-frame step. That read
   alone is 958,720 bits / 0.04 µs = 23,968,000 bits/µs, about 24 Tbit/s.
   With the background maintenance's 16,590 bits/µs, the System row is computed
   on a machine with 23,984,930 bits/µs, 119.5 times the readout-rate rule above. The paper does not model this classical
   step. A parity accumulated record by record as the prime loop measures
   them would need one bit per record measured. The compiler does not
   implement that: such a parity reads every program record at once
   ([Runtime README](../../Runtime/README.md), `wide-parities`).
5. **Services held by the maintenance alone.** The decoder and reset rules
   above give each GB254 block its own share: one decoder and its check
   qubits' resets. The background maintenance of the 158 blocks then holds
   all 158 decoders and all 200,660 qubits/µs of reset bandwidth, leaving
   nothing for the computation's own decodes (8 at once) and resets (6,635
   qubits/µs at once). The compiler's root pre-check and the strict VM both
   refused the first machine (decoders 166 against 158). The System row is
   computed with the sums, 166 decoders and 207,295 qubits/µs. The paper
   does not describe how decoding is shared between memory and processing.
