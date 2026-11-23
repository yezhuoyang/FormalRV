# AliceBob: the LDPC-cat chip with the exponent alone on the block

[The listing of the LDPC-cat chip](../Standard_ldpc_cat/README.md) · [Machine inputs](../README.md) · [Resource findings](../../README.md)

This point is not the audit's row. It answers one question about [the LDPC-cat chip's 11.57 days on 23,619
qubits](../Standard_ldpc_cat/README.md): what do the discrete-logarithm register's accesses to the block cost?
The program, the stages' recipe and the staged options are the same. One input changes, the layout: the
register moves from the block to repetition blocks, and the readout's phase gradient with it.

| | The listing of the chip | This point |
|---|---:|---:|
| Wires on the block `[[5045, 1434, 16]]` | `[0, 1379)`: the exponent and the register | `[0, 1280)`: the exponent |
| Repetition blocks of the registers | 307 | 406 |
| Covering statements of the encoded stage | 52: 34 chains of 17 qubits and one of 246 over rows of the block, 17 repetition blocks | 19: 4 chains of 17 qubits, 15 repetition blocks |
| A run | 11.57 days | **7.81 days** |
| Peak qubits | 23,619 | **22,571** (the paper's chip: 22,593) |
| A prime | 44.12 s | 29.80 s |
| ComputeExponent of one prime | 27.85 s | 15.24 s |
| An addition on the 31 qubits of the register | 60.7 ms | 7.3 ms |
| The word of a lookup, one address value | 80.2 µs | 59.4 µs |
| ReduceExponent and its inverse | 1.86 s | 0.21 s |
| The Fourier readout | 70.7 s | 12.9 s |

The 3.76 days between the two runs are the register's work on the block: its adder's cells, each CNOT onto a
row a chain of 17 qubits and 16 rounds of the block, and the gradient's adder of the readout. The paper keeps
this register, and every other, in the block.

## Files

| File | Content |
|---|---|
| [`AliceBobLdpc_exponent.layout`](AliceBobLdpc_exponent.layout) | md5 `99e7fe76`: `Data LdpcCat16w717 d=16 wires=[0,1280)`, `Aux RepCat13 d=13 wires=[1280,1686)` |
| [`AliceBobLdpc_exponent.machine`](AliceBobLdpc_exponent.machine) | md5 `6ad1996f27f614223d891c00d76ad786`: the machine of [the chip's listing](../Standard_ldpc_cat/README.md) by the same derivation, with `qubits` 22,593 (the board; the peak is below it), `classical_data_bandwidth` 26,850 and `qubit_routing_bandwidth` 170,480 (this run's peaks), `ancilla_bandwidth` 48,776 (the peak of the same stages compiled with `unroll-small` and without `late-items`; this run reserves 17,740, the board gives 41,180) and 406 maintained repetition blocks |
| [`compile.report.json`](compile.report.json) | the staged compiler's report of this point's listing |
| [`vm.json`](vm.json) | the resource VM's output on this point's listing |

The encoded stage and the listing of this point are not stored: the recipe writes them (joined md5
`a940a3fd4df9f33c92fc595f346c7694` and `a7567e82d510495418a1acfd6c2d6dbf`, the md5s the report and the verdict
name). `vm.json` is the VM's output run beside the machine file on the recipe's listing under the name
`ldpc_exponent.sysprog`; its `source` is that name, not a stored file.

## The run

| Item | Value |
|---|---|
| Stages | [`AliceBobLdpcCat.qppm/`](../../../AliceBobLdpcCat.qppm) (md5 `1caa71c4`); the encoded stage (md5 `a940a3fd`) by the `prepare_qec` command of [the chip's recipe](../Standard_ldpc_cat/README.md#reproduce) with this folder's layout (416 s, 4.8 GB with `OCAMLRUNPARAM=o=40`): 218 gadgets, 621 merges, 164 transversal CNOTs between two repetition blocks |
| Compiler | `qec_sys_staged` with the chip's staged options, `cover-overlap` among them (325 s, 5.1 GB) |
| Census | `gate_alphabet --cat`: `CNOT` (66,311 lines), `H` on ancilla qubits (43), X readouts (9,160), Z readouts (4,946); outside a cat qubit's operations `CZ` (9 lines) and `CY` (1) in the five rotation items: the gradient is on repetition blocks, where an item holds its gates itself |
| Verdict | `RESOURCE_VALIDATED`: 675,159,958,262,470 ns (7.81 days a run), peak 22,571 qubits; 4,639 gates, 3 factories, 537 decoders, 26,850 bits/µs of classical data, 170,480 qubits/µs of routing, 17,740 qubits/µs of ancilla supply; 824,213,094 `\|CCZ⟩`, 5,576,140,721 `\|Y+⟩` and at most 9,175 `\|T⟩` states (20 cpu-s, 0.9 GB) |
| The overlap rule | `cover-overlap`, among the chip's staged options, accepts the compile: `[sysc] cover-overlap: 19 covers in 17 units, no two that may face one qubit alive at once; 0 pairs alive together face different qubits`; at the small point with the exponent alone on the block, `24 covers in 21 units` (the VM validates 0.431 s on 3,327 qubits) |

The equal qubit counts of this point and of the paper are not the same chip: the paper's 22,593 are a block
that holds every register, access and routing zones of 11,363 qubits and 27 buffer positions; this point's
22,571 are the block with the exponent and 406 repetition blocks for the other registers.

## Reproduce

The commands of [the chip's recipe](../Standard_ldpc_cat/README.md#reproduce) with

```sh
P=$A/Resource/Inputs/Counterfactual_exponent_block
... --layout $P/AliceBobLdpc_exponent.layout ...          # prepare_qec, output ldpc_exponent.qec
... --machine $P/AliceBobLdpc_exponent.machine ...        # qec_sys_staged, output ldpc_exponent.sysprog
```

and the VM on `ldpc_exponent.sysprog` with that machine.
