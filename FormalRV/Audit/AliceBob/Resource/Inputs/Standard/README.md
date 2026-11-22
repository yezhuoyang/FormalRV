# AliceBob: the repetition-cat program on the machine of the seven-audit standard

[Machine inputs](../README.md) · [Instance](../Instance/README.md) · [Resource findings](../../README.md) · [Paper guide](../../../README.md)

[`AliceBob.machine`](AliceBob.machine) (md5 `5db0555a1d9e87c4a1eb74027cd95751`) is the machine of the listing at
the audit root, [`AliceBob.sysprog/`](../../../AliceBob.sysprog). The machine follows the standard of 10 November 2026
for the machines of the audits: a value the paper states comes first, then a value computed from the paper's
numbers, then one shared value per hardware type; capacities are sized from the paper's board and raised to
the program's peak where the board's is below it.

## The machine

The board is the paper's repetition-cat chip at distance 15: 49,649 qubits, which is 1,712 blocks of 15 data
and 14 measure qubits.

| Field | Value | Source |
|---|---:|---|
| `qubits` | 50,971 | the program's peak, which the VM measures; the paper's chip has 49,649 |
| `decoders` | 1,712 | board: one decoder a block |
| `factories` | 3 | the paper's one `\|CxCxX⟩` factory and two `\|i⟩` factories, here a pool of three that serves either kind |
| `max_parallel_gates` | 23,968 | board: one slot a check, 1,712 × 14 |
| `classical_data_bandwidth` | 49,250 bits/µs | the program's peak; the board's two bits a check and µs give 47,936 |
| `ancilla_bandwidth` | 95,872 qubits/µs | board: four qubits a check and µs |
| `qubit_routing_bandwidth` | 356,160 qubits/µs | the program's peak, 354,060 of it the background rounds of the 1,686 data blocks |
| `decoder_bandwidth` | 14 bits/µs | ours: one block's checks a round |
| `gate1q_ns`, `measure_ns`, `reset_ns`, `route_latency_ns`, `pauli_frame_update_ns` | 25, 550, 250, 100, 40 ns | shared superconducting values |
| `gate2q_ns` | 100 ns | computed: the paper's 1 µs cycle is a reset, two CNOT layers and a readout |
| `decoder_latency_ns` | 9,450 ns | computed: the paper's 10 µs reaction time less the readout |
| `magic_state_latency_ns` | 21,000 ns | the `\|CxCxX⟩` factory's 21 cycles |
| `spec factory_ccz` | 1,566 workspace qubits, 21 µs, 45 output qubits | the paper's Table `tab:adder_reference_factories`; the output is three blocks; its `gates`, `decoders` and bandwidths are ours (half its qubits as checks, one decoder) |
| `spec factory_y` | 153 workspace qubits, 7 µs, 15 output qubits | the same table's `\|i⟩` factory, in the catalog's frame a `\|Y+⟩` state |
| `spec factory` | 1,566 workspace qubits, 21 µs, 15 output qubits | ours: the source of the `\|T⟩` states of the phase-gradient preparation, for which the paper names none (finding A17); it has the `\|CxCxX⟩` factory's contract |

A factory is a service contract: its interior is not compiled, and its output error is not an input of this run.

## The run

| Item | Value |
|---|---|
| Source | [`AliceBob.prog/`](../../../AliceBob.prog), joined md5 `f1b76648` |
| PPM stage | [`AliceBob.qppm/`](../../../AliceBob.qppm), joined md5 `4819be2f`: `prepare_mapped_qppm AliceBob.prog --accx-open`, the form of the other audits' stages, which Lean pins and proves |
| Cat-form PPM stage | [`AliceBobCat.qppm/`](../../../AliceBobCat.qppm), joined md5 `91b71000`: `prepare_mapped_qppm AliceBobCat.prog --and-open` ([`AliceBobCat.prog/`](../../../AliceBobCat.prog) is the header `code RepCat15 d=15` and `use AliceBob.prog`): the same program with every Toffoli the paper's cell, an AND into a clean qubit (`TofAndOpen`), and the Clifford rules of that form |
| Encoded stage | [`AliceBob.qec/`](../../../AliceBob.qec), joined md5 `0eb64bb1`: `prepare_qec AliceBobCat.qppm` with `--code RepCat15 --distance 15 --codes-from ../RepetitionCat.codes`, the arguments of [`../Instance/spec.args`](../Instance/spec.args), `--requires --closed-program` and the options `synth-rotations`, `grid-layers`, `read-frames`, `reset-read`, `reset-read-linear`, `fuse-toffoli`, `fuse-ccz`, `fuse-cx-pair`, `fuse-cx`, `transversal-gates`, `dead-port-read` |
| Execution inputs | [`../Instance/rsa2048.inputs`](../Instance/README.md), md5 `5d486b70` |
| Compiler | `qec_sys_staged AliceBob.qec --machine AliceBob.machine --maintenance background --point rsa2048.inputs --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,layered-rounds,factory-holds,derive-contracts,cat-gates,cat-rotations-outside` (376 s alone, 5.2 GB) |
| Listing | the audit root's [`AliceBob.sysprog/`](../../../AliceBob.sysprog), joined md5 `fe23439b845cf62bd65bab138135c6ae` |
| Census | `gate_alphabet AliceBob.sysprog --cat`: the text holds `CNOT` (599 lines), `H` on ancilla qubits (36), X readouts (1,493) and Z readouts (210); outside a cat qubit's operations it holds `CZ` (9 lines) and `CY` (1), all in the five item gadgets of the rotations that prepare the phase gradient (`cat-rotations-outside`, finding A17) |
| VM | `resource_vm` (`resource_vm.ml` sha1 `0a2ebfcc`), `--json --validate-resources --require-specs --provenance` with `OCAMLRUNPARAM=s=8M,o=60`, `FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`: [`vm.json`](vm.json) |
| Verdict | `RESOURCE_VALIDATED`: 2,025,009,740,062,490 ns (23.44 days a run, 32.1 s of it the Fourier readout and the preparation of its phase gradient), peak 50,971 qubits; 12,779 gates, 3 factories, 1,699 decoders, 49,250 bits/µs of classical data, 356,160 qubits/µs of routing, 95,236 qubits/µs of ancilla supply (10 cpu-s, 0.5 GB) |

The verdict is an upper bound of this listing with every guard taken: each phase correction of the program is
charged, where the paper's count takes half of them. The table values are abstract (`Tanf`, `Tbar` by their
bounds).

What the VM counted on the listing (`vm.json`, `location.opcode_counts`):

| Operation | Count a run |
|---|---:|
| `\|CCZ⟩` states | 824,213,094 |
| `\|Y+⟩` states | 5,576,140,721 |
| `\|T⟩` states (the rotations of the phase gradient, an upper bound) | 9,175 |
| CNOT gates | 10,133,000,968,485 |
| Hadamards (preparations of `\|+⟩` on ancilla qubits, and those of the rotation items) | 25,551,500,512 |
| CZ and CY gates (the rotation items) | 825,750 and 137,625 |
| S gates | 0 |
| a block's round | 1,400 ns |

The VM's report also states, as upper bounds and not as refusals, that 57.6·10⁹ record bits are read by a
frame update before a decode the VM can order after it, and that it cannot show the writes of the source
records (`protocol_findings`, `source_record_reads`), as on the other audits' listings.

## Against the paper

| | Paper (Table `tab:rep_cat_recap`, `d = 15`) | This listing |
|---|---:|---:|
| Qubits | 49,649 | 50,971 (peak) |
| Time of a shot | 24,926,790,112 cycles, 6.92 hours | 23.44 days, ×81.2 |
| Toffoli gates | 756,299,054 as an expectation, 820,036,008 with every correction, the readout left out | 824,213,094 `\|CCZ⟩` states, 30,672 of them the readout's |
| `\|i⟩` states | 2,165,507,424 | 5,576,140,721 `\|Y+⟩` states, every guard taken |
| Fourier readout | not in the shot; its formula gives 1.38·10⁶ cycles, 1.38 s (Sec. `sec:C7-budget`) | 29.8 s: 23.3 ms an exponent qubit, an addition on the 25 qubits of the gradient |

Where the time goes, from the listing's derived contracts (a prime takes 89.37 s; the paper's shot is 1.10 s a
prime):

| Part of one prime | This listing | Share |
|---|---:|---:|
| ComputeExponent (`gLoop1`, 214 windows) | 48.96 s | 54.8% |
| the inverse of ComputeResidue (`gUnloop3`) | 31.22 s | 34.9% |
| ComputeResidue (`gLoop3`) | 7.27 s | 8.1% |
| AccumulateResidue (`gLoop4`) | 1.10 s | 1.2% |
| ReduceExponent and its inverse | 0.81 s | 0.9% |

| Operation | Paper | This listing |
|---|---:|---:|
| a lookup on six address bits | about 1.5 ms (1,491 cycles for `Lookup(6, 20)`) | 168.1 ms: 79.6 ms of power products, 68.0 ms of their release, the rest the copies |
| an addition on 31 qubits | 1.30 ms (`2n` slots of 21 cycles) | 30.9 ms |
| one cell of an adder | two slots, 42 cycles | 546 µs to compute, 378 µs to uncompute |
| a round | 1 µs | 1.4 µs, its routes included |

The listing runs the products of a Toffoli one after another, each a merge of 15 rounds followed by its
decoding, and applies each correction under its record; the paper prepares the cell's states ahead and
measures several parities in one step. The schedule is ours. With 18 more scheduling options the same stages
give 7.99 days a run on a machine with larger service capacities:
[`../Counterfactual_services/`](../Counterfactual_services/README.md).

## Reproduce

From the repository root, with the compiler and the VM built and `nexpr_canon` present. `join DIR FILE` is
`python3 scripts/program_sources.py join DIR FILE`.

```sh
A=FormalRV/Audit/AliceBob; B=compiler/_build/default
$B/analysis/system_sensitivity/prepare_mapped_qppm.exe $A/AliceBob.prog --accx-open -o ab.qppm
$B/analysis/system_sensitivity/prepare_mapped_qppm.exe $A/AliceBobCat.prog --and-open -o ab.cat.qppm
$B/bin/prepare_qec.exe ab.cat.qppm --code RepCat15 --distance 15 \
  --codes-from $A/Resource/Inputs/RepetitionCat.codes $(cat $A/Resource/Inputs/Instance/spec.args) \
  --requires --closed-program --opt synth-rotations --opt grid-layers --opt read-frames \
  --opt reset-read --opt reset-read-linear --opt fuse-toffoli --opt fuse-ccz --opt fuse-cx-pair \
  --opt fuse-cx --opt transversal-gates --opt dead-port-read -o ab.qec
$B/bin/qec_sys_staged.exe ab.qec --machine $A/Resource/Inputs/Standard/AliceBob.machine \
  --maintenance background --point $A/Resource/Inputs/Instance/rsa2048.inputs \
  --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,layered-rounds,factory-holds,derive-contracts,cat-gates,cat-rotations-outside \
  -o ab.sysprog
$B/bin/gate_alphabet.exe ab.sysprog --cat    # exit 1: the rotation items' CZ and CY
OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
  ftq_vm/ocaml/_build/default/resource_vm.exe $A/AliceBob.sysprog --json --validate-resources \
  --require-specs --provenance --machine $A/Resource/Inputs/Standard/AliceBob.machine \
  --inputs $A/Resource/Inputs/Instance/rsa2048.inputs
```

`ab.qppm`, `ab.cat.qppm`, `ab.qec` and `ab.sysprog` are the joined texts of `AliceBob.qppm/`, `AliceBobCat.qppm/`, `AliceBob.qec/` and `AliceBob.sysprog/`. `prepare_qec ab.qppm --opt cat-cells` with the other options as above writes the same `ab.qec`.
