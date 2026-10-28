# Assumed parameter point and machine (chosen where the paper is silent)

[Inputs](../README.md) · [Validation](../../Reports/Validation.md)

By user decision of 19 October 2026, the audit does not ask the authors for
missing inputs. Where Beverland et al. (arXiv 2211.07629v1) do not specify a
value, we choose one, keep it in this folder, separate from the public
[`PublicKnown.inputs`](../PublicKnown.inputs) and
[`paper_ns_e4.machine`](../paper_ns_e4.machine), and report it as a gap. Every
result computed from these files is a result **at our assumed point**: it is
not a reproduction of the paper's 8.72M-qubit / 17 h 43 min figure.

## `Assumed.inputs` (the parameter point)

| Name | Value | Kind | Source |
|---|---|---|---|
| `bits`, `g`, `wExp`, `wMul`, `N`, `gInv` | 2048, 7, 5, 5, RSA-2048, `7^-1 mod N` | public | `PublicKnown.inputs` (unchanged) |
| `cm` | 44 | **chosen** | coset padding of the later QDK factoring sample (8 Feb 2024), whose formulas give padding 44 for RSA-2048; not recovered from the 2022 Rust implementation |
| `nA`, `ehL` | 2048, 1024 | **chosen** | exponent widths of the same QDK sample (2048/1024; 3,072 exponent bits, as in Gidney–Ekerå 2021) |
| `W`, `gSep`, `pieceLen`, `tSize` | 2048, 2048, 2092, 1024 | derived | source contract: `W = bits`, `gSep = bits`, `pieceLen = bits + cm`, `tSize = 2^(wExp+wMul)` |
| `numMults`, `numWin`, `numWinMul` | 615, 615, 419 | derived | `ceilDiv(nA+ehL, wExp)`, `numWin = numMults`, `ceilDiv(bits+cm, wMul)` |
| `windowRecords`, `readBase`, `recSlots` | 2,617,074; 1,609,500,510; 1,609,503,582 | derived | contract formulas; `recSlots` is the least value `readBase + nA + ehL <= recSlots` allows |
| `Ninv` | `N^-1 mod 2^(bits+cm)` (2,092 bits) | derived | exact; `N*Ninv mod 2^(bits+cm) = 1` checked |
| `pBase` … `ctrl`, `cb` | 0, 2093, 4186, 6278, 8371, 8455, 8460; 8461 | **chosen (tight)** | the least register bases the contract's layout inequalities allow (`zoneStride(5,5) = 84`); `cb = ctrl + 1`, the program's record base |
| `T`, `Tbar` | `bound[527738880,0,N]`, `bound[34585895239680,0,4294967295]` | derived bounds | table sizes from the contract; contents bounded, not listed, as in the GE2021 point |
| `tSynth`, `synthAnc`, `synthBits` | GE2021's three rotation tables (3,043 entries, nonzero to depth 32) | reused | the certified rotation words the compiler walks; reused as the Vanilla audit does |

`ehM`, `ehD`, `ehA`, `ehR0`, `ehB` and `w` are declared but unused by the
program body and stay unbound.

## `AssumedListing.inputs` (the same point, as the System listing reads it)

The VM binds the parameters of the compiled `.sysprog`, not those of the source.
The listing is compiled at `Assumed.inputs`, which folds `bits`, `wExp` and `wMul`
into it, so they are not its parameters and are left out. `w`, `ehM`, `ehD`,
`ehA`, `ehR0` and `ehB` stay on the listing's parameter line although no
instruction reads them; they are bound to 0. The listing reads the tables `T`, `Tbar`, `synthAnc`
and `synthBits` but not `tSynth`, which is left out. Every other value is the one in `Assumed.inputs`.

## `assumed_ns_e4.machine` (the machine)

The paper's fields are kept: 8.72M qubits, 18 factories, 50/50/100 ns gate and
measurement times, 72.8 µs factory latency. The ten services the paper does
not fix are chosen by the recipe of the GE2021 audit's full-paper machine,
applied to Beverland's own layout (25,481 tiles of 338 qubits, 169 measure
qubits each; one QEC round = 4×50 + 2×100 = 400 ns, `logical_step_ns` 5,200 =
13 rounds):

| Field | Value | Kind | Derivation |
|---|---:|---|---|
| `reset_ns` | 100 ns | **chosen** | equal to the measurement time (the paper's model has no separate reset) |
| `route_latency_ns` | 400 ns | **chosen** | one QEC round to open a corridor (GE2021 recipe: one cycle) |
| `decoder_latency_ns` | 10,000 ns | **chosen** | the 10 µs reaction time of Gidney–Ekerå 2021, whose algorithm Beverland adopts |
| `pauli_frame_update_ns` | 40 ns | **chosen** | the GE2021 audit's value |
| `decoders` | 25,481 | **chosen** | one streaming decoder per tile |
| `max_parallel_gates` | 4,306,289 | **chosen** | every measure qubit in one gate of the densest layer (25,481 × 169) |
| `ancilla_bandwidth` | 43,062,890 qubits/µs | **chosen** | every measure qubit reset within one 100 ns reset |
| `classical_data_bandwidth` | 43,062,890 bits/µs | **chosen** | every outcome sent within its 100 ns readout |
| `qubit_routing_bandwidth` | 21,531,445 qubits/µs | **chosen** | every tile's 338 qubits reconnected within one 400 ns route |
| `decoder_window_rounds` | 10 | **chosen** | the value the user chose for the GE2021 and Gidney2025 machines (one decoder per surface block needs a batch of at least 9 rounds); required once contracts print `decode_batch_rounds` |

The `spec factory` contract (required by `request_magic`; the QEC requests only
`|T>`) keeps the paper's factory: 5,760 workspace qubits and a 72.8 µs latency.
Its other fields are **chosen** by the same rules, scaled to the factory: an
output patch of `d^2 = 169` qubits; 18 decoders (one per 338-qubit tile,
rounded up); 2,880 gates (every factory measure qubit in one layer);
28,800 bits/µs (each of those outcomes per 100 ns readout); and 169 qubits/µs
of routing (one output patch per µs, as in the GE2021 audit).

The listing (single-tile `Surface` blocks for every wire, background maintenance) prints no maintenance
inputs, so the file restates none; the strict VM (`--require-specs`) would require them word for word. The
System listing is compiled against this file.

The file is in the canonical form `qec_sys_staged --canonical-machine` prints.
Factory output remains the paper's 99%-confidence round model, not a
deterministic delivery contract.
