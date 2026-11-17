# AliceBob: the same stages with more scheduling options and larger service capacities

[The listing of the standard machine](../Standard/README.md) · [Machine inputs](../README.md) · [Resource findings](../../README.md)

This point is not the audit's row. It answers one question about [the standard machine's 23.44 days](../Standard/README.md):
how much of that time is the staged compiler's basic schedule? The source, the PPM stage, the encoded stage
and the instance are the same. Two things change: 18 scheduling options are added, and the machine offers
more decoders, gate slots and bandwidth than the paper's board of 1,712 blocks.

## The machine

[`AliceBob_services.machine`](AliceBob_services.machine) (md5 `c9f99beb1e7932c249c629d7d6edbefd`) is
[`../Standard/AliceBob.machine`](../Standard/AliceBob.machine) with five capacities raised. The run reserves
less than it is offered:

| Field | Standard machine | Offered here | Reserved by this run |
|---|---:|---:|---:|
| `decoders` | 1,712 | 6,028 | 1,874 |
| `max_parallel_gates` | 23,968 | 84,392 | 26,152 |
| `classical_data_bandwidth` (bits/µs) | 49,250 | 168,784 | 61,760 |
| `qubit_routing_bandwidth` (qubits/µs) | 356,160 | 1,748,120 | 541,720 |
| `ancilla_bandwidth` (qubits/µs) | 95,872 | 337,568 | 104,608 |
| `qubits` | 50,971 | 50,971 | 50,940 (peak) |

The capacities offered are what the same recipe reserves on a machine without limits. Three attempts to offer
less were refused, and are why the offer stays there:

- on the standard machine, by the compiler: with these options the background rounds of the 1,686 data blocks
  reserve 290 qubits/µs of routing each, 488,940 against 356,160;
- with the board's decoders, gate slots and ancilla supply and enough routing, by the compiler: the
  `|CCZ⟩` factory's contract asks for 783 gate slots, and 364 are left beside the 23,604 that these options
  reserve for the blocks' rounds;
- with every capacity set to the "reserved" column above, the compiler lays another schedule and the VM
  refuses it (61,816 bits/µs of classical data against 61,760): the schedule depends on the offer.

## The run

| Item | Value |
|---|---|
| Stages and inputs | those of [`../Standard`](../Standard/README.md): the audit root's `AliceBob.qec/` (md5 `0eb64bb1`), `../Instance/rsa2048.inputs` (md5 `5d486b70`) |
| Compiler | `qec_sys_staged` with `--maintenance background`, the point, and `--opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,route-rounds,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,late-prep,wide-loops,guard-windows,factory-holds,derive-contracts,cat-gates,cat-rotations-outside`. `frame-order`, which the Gidney2025 recipe also names, is refused on this program at C4 (two record-frame orders of `powerProductRelease` not proved). With `trip-clocks` and `dyadic-clocks` as well the compiler writes a listing the VM refuses (`RECORD_NOT_READY`: in `gGradientPrep`, the loop of the rotations' words reads a record 20 ms before its write completes); before the Fourier readout was in the program the two options were part of this point, which then gave 6.22 days. |
| Listing | [`AliceBob.sysprog/`](AliceBob.sysprog) here, joined md5 `783e292dbdc0f4d3ac9e2abd99056b7e`; `gate_alphabet --cat`: CNOT gates and Hadamards on ancilla qubits, and the `CZ` (9 lines) and `CY` (1) of the rotation items (finding A17) |
| VM | the VM and environment of the standard run: [`vm.json`](vm.json) |
| Verdict | `RESOURCE_VALIDATED`: 690,211,673,789,140 ns (7.99 days a run, ×27.7 of the paper's shot, ×0.341 of the standard machine's listing), peak 50,940 qubits; 824,213,094 `\|CCZ⟩`, 5,576,140,721 `\|Y+⟩` and at most 9,175 `\|T⟩` states; a round of 1,100 ns (8 cpu-s) |

## What the options change

| Operation | Standard listing | This listing | Paper |
|---|---:|---:|---:|
| one prime | 89.37 s | 30.46 s | 1.10 s |
| ComputeExponent of one prime | 48.96 s | 15.17 s | |
| a lookup on six address bits | 168.1 ms | 69.1 ms | about 1.5 ms |
| its power products, and their release | 79.6 ms, 68.0 ms | 28.8 ms, 32.7 ms | |
| an addition on 31 qubits | 30.9 ms | 6.1 ms | 1.30 ms |
| one cell of an adder, and its uncomputation | 546 µs, 378 µs | 112 µs, 92 µs | two slots of 21 cycles |
| a round | 1.4 µs | 1.1 µs | 1 µs |

The remaining factor of 27.7 is in the same places: a lookup is 46 times the paper's and an addition 5 times.
The options are scheduling claims of the staged compiler that the VM checks on the listing; none of them has
a Lean statement.

## Reproduce

As [`../Standard`](../Standard/README.md#reproduce), with this folder's machine and the option list above;
the VM on `Counterfactual_services/AliceBob.sysprog` with `--machine Counterfactual_services/AliceBob_services.machine`.
