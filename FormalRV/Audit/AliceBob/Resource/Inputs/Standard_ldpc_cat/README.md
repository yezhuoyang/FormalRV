# AliceBob: the program on the LDPC-cat chip, on a machine of the seven-audit standard

[Machine inputs](../README.md) · [The repetition-cat chip's machine](../Standard/README.md) · [The exponent alone on the block](../Counterfactual_exponent_block/README.md) · [Instance](../Instance/README.md) · [Resource findings](../../README.md) · [Paper guide](../../../README.md)

[`AliceBobLdpc.machine`](AliceBobLdpc.machine) (md5 `6d71d3932cfcd8691c9cad12c12a82f1`) is the machine of the
listing in this folder, [`AliceBobLdpc.sysprog/`](AliceBobLdpc.sysprog): the audit's program on the paper's
headline chip, one LDPC-cat block `[[5045, 1434, 16]]` and repetition blocks of distance 13 (the paper: 22,593
qubits, 7.84 hours a shot, 3.14 days). The machine follows the standard of 10 November 2026 for the machines
of the audits, as [the repetition-cat chip's](../Standard/README.md) does: a value the paper states comes
first, then a value computed from the paper's numbers, then one shared value per hardware type; capacities are
sized from the paper's board and raised to the program's peak where the board's is below it.

The resource VM validates the listing: **11.57 days a run on a peak of 23,619 qubits**, 1,026 qubits more than
the paper's chip. Its schedule keeps the rule that two covering blocks facing one data qubit are not alive at
once: the staged compiler's check of that rule accepts the compile, 52 covers in 36 units
([below](#the-overlap-rule)).

## The layout

[`AliceBobLdpc.layout`](AliceBobLdpc.layout) (md5 `0be397aa`) places the program's 1,686 wires on two kinds
of block:

| Wires | Register | Block |
|---|---|---|
| `[0, 1379)` | the exponent (1,280 wires) and the discrete-logarithm register (99) | the block `LdpcCat16w717 [[5045, 1434, 16]]`, logical qubits 0 to 1,378 |
| `[1379, 1686)` | the accumulator, the residue, the helper, the address and the lookup's 64 product wires | 307 blocks of `RepCat13` |

The paper stores every logical data qubit in the block (Sec. `sec:ldpc-cat-layout`) and uses the buffer
positions of the repetition layer for the states of its factories. Here the two registers of ComputeExponent
are on the block: the word of its lookup is written onto the register through one covering chain, and the
register's addition runs on rows of the block. The other registers are repetition blocks: a family of the
layout is a range of wires, and the program has 1,686 wires where the block has 1,434 logical qubits (the
lookup computes all `2^w` power products on `2^w` wires). With the exponent alone on the block the same recipe
gives [7.81 days on 22,571 qubits](../Counterfactual_exponent_block/README.md).

The phase gradient of the Fourier readout stands on the wires of the discrete-logarithm register
(`gradBase = dlogBase`, [Instance](../Instance/README.md)), so on the block. Its rotations are Clifford+T words
whose items hold a Y-controlled gate (finding A17); on a block with several logical qubits that gate is a call
of the row's ladder, `logicalLadderY__LdpcCat16w717`, which the staged option `cat-rotations-outside` leaves
as written with the items that call it.

## The machine

The board is the paper's LDPC-cat chip (Sec. `sec:ldpc-factories`, Eq. `eq:ntotal-ldpc-num`): 22,593 qubits.

| Part of the board | Qubits | Source |
|---|---:|---|
| the block: 5,045 data and 3,611 check qubits | 8,656 | `Γ_LDPC`, Eq. `eq:Gamma-ldpc` |
| the repetition layer: 27 buffer positions of 26 qubits | 702 | "8656 + 27 × 26 + 1872 = 11 230" |
| the factories: one `\|CxCxX⟩` and two `\|i⟩` | 1,872 | Table `tab:adder_reference_factories` |
| global routing: 977 at the factories, 2,560 address rows, 2,066 of access and routing at the work zone | 5,603 | Eq. `eq:Gamma-global-ldpc` |
| the access zone over the exponent, used by the final transform only | 5,760 | Eq. `eq:Gamma-qft` |

As blocks the board is the LDPC-cat block and, in its other 13,937 qubits, 557 blocks of 13 data and 12 measure
qubits: 558 blocks, 3,611 + 557 × 12 = 10,295 checks.

| Field | Value | Source |
|---|---:|---|
| `qubits` | 23,619 | the program's peak, which the VM measures; the paper's chip has 22,593 |
| `decoders` | 558 | board: one decoder a block |
| `factories` | 3 | the paper's one `\|CxCxX⟩` factory and two `\|i⟩` factories, here a pool of three that serves either kind |
| `max_parallel_gates` | 10,295 | board: one slot a check |
| `classical_data_bandwidth` | 24,474 bits/µs | the program's peak; the board's two bits a check and µs give 20,590 |
| `ancilla_bandwidth` | 41,180 qubits/µs | board: four qubits a check and µs |
| `qubit_routing_bandwidth` | 200,370 qubits/µs | the program's peak, 103,210 of it the background rounds: 47,950 for the block and 180 for each of the 307 repetition blocks |
| `decoder_bandwidth` | 3,611 bits/µs | computed: the paper gives the block the reaction time of a repetition code (10 µs, Sec. `sssec:layout_connectivity`), so its decoder reads the block's 3,611 checks each 1 µs cycle |
| `gate1q_ns`, `measure_ns`, `reset_ns`, `route_latency_ns`, `pauli_frame_update_ns` | 25, 550, 250, 100, 40 ns | shared superconducting values |
| `gate2q_ns` | 100 ns | computed: the paper's 1 µs cycle is a reset, two CNOT layers and a readout |
| `decoder_latency_ns` | 9,450 ns | computed: the paper's 10 µs reaction time less the readout |
| `magic_state_latency_ns` | 21,000 ns | the `\|CxCxX⟩` factory's 21 cycles |
| `spec factory_ccz` | 1,566 workspace qubits, 21 µs, 39 output qubits | the paper's Table `tab:adder_reference_factories`; the output is three blocks of distance 13; its `gates`, `decoders` and bandwidths are ours (half its qubits as checks, one decoder) |
| `spec factory_y` | 153 workspace qubits, 7 µs, 13 output qubits | the same table's `\|i⟩` factory, in the catalog's frame a `\|Y+⟩` state |
| `spec factory` | 1,566 workspace qubits, 21 µs, 13 output qubits | ours: the source of the `\|T⟩` states of the phase-gradient preparation, for which the paper names none (finding A17); it has the `\|CxCxX⟩` factory's contract |
| `spec inputs.maintenance@LdpcCat16w717`, `@RepCat13` | `blocks: 1`; `blocks: 307`, `logical_ancilla: 1` | the layout: the blocks the background rounds maintain, the inputs the compiler asks for (`required_machine_inputs` of the report) |

Where the board is below the program, and where the standard has no rule for this chip:

- **Qubits.** The peak is 23,619, the board 22,593. The peak is 8,656 for the block, 7,675 for the 307 repetition
  blocks and 7,288 for factories, ports, covering chains (the chain under a lookup's word has 246 qubits),
  merges and the check qubits of the block's rounds inside a product.
- **One decoder for a block of 3,611 checks.** One decoder a block is the standard's rule, and the paper gives
  the block the reaction time of a repetition code. The machine has one decoder rate. Set to the block's checks
  a cycle, it lets a decoder read a 16-round window of the block in 16 µs, and a 13-round window of a repetition
  block (156 bits) in 43 ns; a rate of a repetition block's own 12 checks a cycle would take 13 µs for that
  window, as the repetition-cat chip's machine takes 15 µs for a window of 15 rounds. The figure of this listing
  is to that extent lower than one on the repetition-cat chip's rule.
- **The access and routing zones.** The machine has a number of qubits and no zones. The board's 11,363 qubits
  of global routing and access are not requested as zones by the listing: its covering chains, ports and merge
  qubits are requested when used.

A factory is a service contract: its interior is not compiled, and its output error is not an input of this run.

## The run

| Item | Value |
|---|---|
| Source | [`AliceBobLdpc.prog/`](../../../AliceBobLdpc.prog), joined md5 `a2f0dc6c`: the header `code RepCat13 d=13` and `use AliceBob.prog`. Every gadget and the main program are those of [`AliceBob.prog/`](../../../AliceBob.prog); a program's header names the code of its ancilla blocks, and this chip's is distance 13 |
| PPM stage | [`AliceBobLdpc.qppm/`](../../../AliceBobLdpc.qppm), joined md5 `cb21704e`: `prepare_mapped_qppm AliceBobLdpc.prog --accx-open`; the text of `AliceBob.qppm` but for its first line |
| Cat-form PPM stage | [`AliceBobLdpcCat.qppm/`](../../../AliceBobLdpcCat.qppm), joined md5 `1caa71c4`: `prepare_mapped_qppm AliceBobLdpcCat.prog --and-open` (the header `code RepCat13 d=13` and `use AliceBob.prog`); the text of `AliceBobCat.qppm` but for its first line |
| Codes | [`../RepetitionCat.codes`](../RepetitionCat.codes) followed by [`../LdpcCat.codes`](../LdpcCat.codes) without its first line (md5 of the joined file `27fceb7a`) |
| Encoded stage | [`AliceBobLdpc.qec/`](../../../AliceBobLdpc.qec), joined md5 `f61ea7e3bb6c5916e945bc6c08f9cfb3`: `prepare_qec AliceBobLdpcCat.qppm` with `--code RepCat13 --distance 13`, the codes, `--layout AliceBobLdpc.layout`, the arguments of [`../Instance/spec.args`](../Instance/spec.args), `--requires --closed-program --point rsa2048.inputs` and the options `synth-rotations`, `grid-layers`, `read-frames`, `reset-read`, `reset-read-linear`, `fuse-toffoli`, `fuse-ccz`, `fuse-cx-pair`, `fuse-cx`, `cover-gates`, `cover-fanout`, `transversal-cx`, `dead-port-read`, `clone-by-value`, `literal-choices`, `shape-copies`, `site-bounds` (371 s, 5.1 GB with `OCAMLRUNPARAM=o=40`). The compiler of commit `10c80bac4` writes this file byte for byte; that of `dd61f86a9` states other bounds in 51 `requires` lines and changes no operation. 224 gadgets, 668 merges, 61 reset reads proved, 151 transversal CNOTs between two repetition blocks, 52 covering statements |
| Execution inputs | [`../Instance/rsa2048.inputs`](../Instance/README.md), md5 `5d486b70` |
| Compiler | `qec_sys_staged AliceBobLdpc.qec --machine AliceBobLdpc.machine --maintenance background --point rsa2048.inputs --opt pack-calls,late-items,pipeline-loops,colour-rounds,parallel-decode,layered-rounds,factory-holds,derive-contracts,cat-gates,cat-rotations-outside,pack-loops,case-windows,min-arms,cover-overlap` (187 s, 4.9 GB with `OCAMLRUNPARAM=o=40`); [`compile.report.json`](compile.report.json). `cat-rotations-outside`: 3 rotation items left as written with the 1 Y ladder they call; the two items that call the Z ladder are rewritten with it. `cover-overlap`: `[sysc] cover-overlap: 52 covers in 36 units, no two that may face one qubit alive at once; 0 pairs alive together face different qubits` |
| Listing | [`AliceBobLdpc.sysprog/`](AliceBobLdpc.sysprog), joined md5 `99d44ebf499400adf10f274c462412c0` |
| Census | `gate_alphabet AliceBobLdpc.sysprog --cat`: the text holds `CNOT` (89,408 lines), `H` on ancilla qubits (64), X readouts (10,206) and Z readouts (5,288); outside a cat qubit's operations it holds `CY` (1,434 lines, the Y ladder's alternatives, one a row of the block) and `CZ` (1, in the item that calls it): the rotations that prepare the phase gradient (`cat-rotations-outside`, finding A17) |
| VM | `resource_vm` (`resource_vm.ml` sha1 `0a2ebfcc`), `--json --validate-resources --require-specs --provenance` with `OCAMLRUNPARAM=s=8M,o=60`, `FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`: [`vm.json`](vm.json) |
| Verdict | `RESOURCE_VALIDATED`: 999,704,798,731,295 ns (11.57 days a run, 73.3 s of it the Fourier readout and the preparation of its phase gradient), peak 23,619 qubits; 4,767 gates, 3 factories, 420 decoders, 24,474 bits/µs of classical data, 200,370 qubits/µs of routing, 19,080 qubits/µs of ancilla supply (51 cpu-s, 1.6 GB) |

The staged options differ from the repetition-cat chip's recipe in six places: `late-items`, `pack-loops`,
`case-windows`, `min-arms` and the check `cover-overlap` are added and `unroll-small` is left out. `pack-loops`
lets the rounds of two blocks of a product run together, `case-windows` makes the cases of one layer one
moment, `min-arms` bounds the cascade that copies `min(w1, m − j·w1)` exponent qubits by the arm taken, and
`late-items` moves a covering block's request to its first use, without which two covers of one cell are
alive together (below). `cover-overlap` changes no byte of the listing. With `qubits` and the three bandwidths left open (200,000 qubits, 10⁷ a µs) the compiler lays the same
schedule (the same contracts, runtime, peak and reservations), so the peaks are those of the schedule and not
of the offer.

The verdict is an upper bound of this listing with every guard taken: each phase correction of the program is
charged, where the paper's count takes half of them. The table values are abstract (`Tanf`, `Tbar` by their
bounds).

What the VM counted on the listing (`vm.json`, `location.opcode_counts`):

| Operation | Count a run |
|---|---:|
| `\|CCZ⟩` states | 824,213,094 |
| `\|Y+⟩` states | 5,576,140,721 |
| `\|T⟩` states (the rotations of the phase gradient, an upper bound) | 9,175 |
| CNOT gates | 1,201,494,983,726,146 |
| Hadamards (preparations of `\|+⟩` on ancilla qubits, and those of the rotation items) | 119,503,210,048 |
| CZ and CY gates (the rotation items and their Y ladder) | 146,800 and 146,800 |
| S gates | 0 |
| rounds of the block, at 3,300 ns | 302,940,848,101 |
| a repetition block's round | 1,400 ns |

The states are those of the repetition-cat chip's listing: the program is the same. The VM's report also states,
as upper bounds and not as refusals, that 60.1·10⁹ record bits are read by a frame update before a decode the VM
can order after it, and that it cannot show the writes of the source records (`protocol_findings`,
`source_record_reads`), as on the other audits' listings.

## The covering statements

The encoded stage holds 52 statements that lay a block over logical rows of another block:

| Cover | Statements | Where |
|---|---:|---|
| a chain of 17 qubits (`Chain17Zd16`) over one row of the block | 34 | the cells of the adder on the register (18: 5 in the first cell, 6 in an interior cell, 3 and 4 in their uncomputations), the cascades between rails of the block (6), the readout of the exponent and of the register (9), one mask preparation |
| a chain of 246 qubits (`Chain246Zd16`) over the union of the register's 31 rows | 1 | ComputeExponent: the word of the lookup, one layer of CNOT gates a table word selects (`cover-fanout`) |
| a fresh repetition block over a repetition block | 17 | a CNOT from a qubit of the block onto a repetition block (the cover is over the repetition block), and the CNOTs between repetition blocks that the transversal rule does not take |

A CNOT between two repetition blocks is a transversal gate (151 statements, `transversal-cx`).

## The overlap rule

On the paper's chip the qubit that faces a data qubit of the block is one fixed qubit (Sec.
`sec:ldpc-cat-zaccess`), so two covers whose supports share a data qubit cannot be alive together. The staged
option `cover-overlap` checks it on the schedule: a cover is alive from the start of its request to the end of
its last readout; two covers of one block whose supports may share a data qubit must not be alive at once; a
case it cannot decide is refused. It reads every covered block, a repetition block under a fresh one included,
and never tells apart two rows that are not numbers in their unit.

| Compile | Result of `cover-overlap` |
|---|---|
| this listing: full size, this machine, the options above | accepted: `[sysc] cover-overlap: 52 covers in 36 units, no two that may face one qubit alive at once; 0 pairs alive together face different qubits`. Every pair of covers that could meet is ordered in time; the listing is the bytes of the compile without the option |
| full size, without `late-items` | refused on a pair alive together: `gidneyFirst__Data: the cover of … Chain17Zd16[6] X[Data[(rv_database + 2)/1434][(rv_database + 2)%1434]] is alive from 0 ns to 164300 ns and the cover of … Chain17Zd16[9] X[Data[(rv_database + 3)/1434][(rv_database + 3)%1434]] from 0 ns to 584326 ns: they are not shown to face different qubits`: `pack-calls` requests both chains of the adder's first cell at the unit's start |
| the small point (two primes, a 4-bit exponent, the block `[[53, 34, 2]]` holding the exponent and the register), the options above | accepted: `102 covers in 44 units`; the VM validates 0.475 s on 2,983 qubits |
| the small point without `late-items` | refused: `gidneyMeasInteriorRev__i_v6: the cover of … X[Data[(rv_database + 22)/34][(rv_database + 22)%34]] is alive from 0 ns to 4225 ns and the cover of … X[Data[(rv_database + 21)/34][(rv_database + 21)%34]] from 0 ns to 21755 ns: they are not shown to face different qubits` |

Two places of the full-size schedule are decided by what the check verifies there, and not by the order of
two printed times alone:

- **A decode listed in two forms.** A decode whose width is not a number and may pass the widest band whose
  input fits the decoder's latency (3,611 bits/µs × 9,450 ns: 34,123 bits) is listed by the scheduler in its
  plain form and in its form with an input phase, one after the other, each under its presence. The adder's
  cells on the block hold one: the syndrome of a product on two rows that the compiler does not place in one
  block. The check reads the pair as the unit's one decode where both read the same records over the same
  rounds from the same start and their two counts are the scheduler's for that width at the machine's
  threshold, which it computes again; any other pair is two operations and is refused.
- **A count written as a minimum.** The cascade that copies exponent qubits onto the address runs
  `min(6, 1280 − 6j)` times, written with presences; the end of its last cover reads that count. The check
  takes a minimum whose identity it proves at its arm that is a number: the cascade's covers end by
  86,727 × 5 + 77,237 = 510,872 ns, before the first cover of the power products at 533,036 ns.

## Against the paper

| | Paper (Sec. `sec:ldpc-cat-b`, `(d_rep, d_LDPC) = (13, 16)`) | This listing | [The exponent alone on the block](../Counterfactual_exponent_block/README.md) |
|---|---:|---:|---:|
| Qubits | 22,593 | 23,619 (peak) | 22,571 |
| Time of a shot | 28,227,082,456 cycles, 7.84 hours | 11.57 days, ×35.4 | 7.81 days, ×23.9 |
| A prime | 1.25 s (the shot over 22,658 primes) | 44.12 s | 29.80 s |
| Toffoli gates | 756,299,054 as an expectation, 820,036,008 with every correction, the readout left out | 824,213,094 `\|CCZ⟩` states, 30,672 of them the readout's | the same |
| `\|i⟩` states | 2,165,507,424 | 5,576,140,721 `\|Y+⟩` states, every guard taken | the same |
| Fourier readout | not in the shot; `T_QFT = 1280 × 1108`, 1.42 s (Sec. `sec:ldpc-cat-b-duration`) | 70.7 s: 55.2 ms an exponent qubit, an addition on the 25 qubits of the gradient on the block; with the gradient's preparation 73.3 s | 12.9 s, 14.2 s |
| Logical qubits of the block in use | every register (the block has 1,434) | 1,379: the exponent and the register | the exponent's 1,280 |
| Repetition blocks | 27 buffer positions | 307 blocks of the registers, and those of ports and covers | 406 |
| Covering statements | | 52: 35 chains over rows of the block | 19: 4 chains |

Where the time goes, from the listing's derived contracts (a prime takes 44.12 s):

| Part of one prime | This listing | Share | The exponent alone on the block | The repetition-cat listing |
|---|---:|---:|---:|---:|
| ComputeExponent (`gLoop1`, 214 windows) | 27.85 s | 63.1% | 15.24 s | 48.96 s |
| the inverse of ComputeResidue (`gUnloop3`) | 11.46 s | 26.0% | 11.43 s | 31.22 s |
| ComputeResidue (`gLoop3`) | 2.59 s | 5.9% | 2.57 s | 7.27 s |
| ReduceExponent and its inverse, on the register | 1.86 s | 4.2% | 0.21 s | 0.81 s |
| AccumulateResidue (`gLoop4`) | 0.35 s | 0.8% | 0.35 s | 1.10 s |

A window of ComputeExponent is 130.1 ms: the addition on the 31 qubits of the register on the block 60.7 ms,
the release of the power products 37.0 ms, the power products 22.0 ms, the word of the lookup 5.1 ms, the X
readouts of the register 4.3 ms, and two cascades that copy six exponent qubits onto the address, 0.52 ms
each. Outside the primes: the last pass of ComputeExponent and its phaseups 31.3 s (`tailAfterPrimes`), the
exponent's 1,280 Hadamards 0.37 s, the readout and its gradient 73.3 s.

| Operation | Paper | This listing | On repetition blocks (the exponent alone on the block) |
|---|---:|---:|---:|
| the word of a lookup onto the register, one address value | part of a lookup of about 1.6 ms (1,554 cycles for `Lookup(6, 20)`) | 80.2 µs: one chain of 246 qubits over the register's 31 rows, one layer under the table word, one product with the control, 16 rounds of the block | 59.4 µs, a transversal gate a selected bit |
| an addition on the 31 qubits of the register | 1.30 ms (`2n` slots of 21 cycles) | 60.7 ms | 7.3 ms |
| one cell of that adder | two slots, 42 cycles | 967 µs to compute, 914 µs to uncompute: five or six CNOTs onto rows of the block, each a chain of 17 qubits and 16 rounds of the block | 107 µs, 135 µs |
| a lookup on six address bits onto repetition blocks (ComputeResidue) | about 1.6 ms | 61.8 ms | 61.8 ms |
| a CNOT from an exponent qubit of the block onto a repetition block | | 86.7 µs: a fresh block over the target, one product with the qubit's weight-one operator, 16 rounds of the block | 86.7 µs |
| a Hadamard on an exponent qubit | a preparation of `\|+⟩` | 287.7 µs | 287.7 µs |
| a round | 1 µs | 3.3 µs for the block, 1.4 µs for a repetition block | the same |

Against the paper's operations the adder on the block is 47 times its 1.30 ms and one cell 23 times its 42
cycles: a cell's CNOTs onto the block each wait for 16 rounds of the one block at 3.3 µs, one after the other.
The repetition-cat chip's listing is 23.44 days on 50,971 qubits under another recipe (no `late-items`,
`pack-loops`, `case-windows` or `min-arms`, and a decoder rate of a repetition block).

## The fault budget of a run

At the paper's rates for this chip the locations of a run of this listing give a fault budget `Λ ≤ 1.7049`,
and a run gives the good pair with probability at least 0.0227, at most 44.06 expected runs (the paper: a
failure of 4.16% a shot, 9.60 shots). Proved in Lean from the counts below, which are stated inputs
([`StochasticSuccess`](../../../Semantic/Compilation/StochasticSuccess.lean): `ldpc_budget`, `ldpc_value`;
[`PointFault`](../../../Semantic/Validation/PointFault.lean): `ldpc_success_at_point`,
`ldpc_expected_runs_at_point`; finding A20). A cycle of every block is counted in each microsecond of the
listing, as for the repetition-cat chip and in the System row of the expected-attempts table.

| Locations | Count | Rate | Budget |
|---|---:|---:|---:|
| cycles of the 307 wires on repetition blocks: 999,704,798,732 cycles each | 306,909,373,210,724 | `4.3644·10⁻¹⁵`: the paper's fit for a logical cycle at distance 13, `5.67·10⁻¹⁴`, over its 13 cycles | 1.3395 |
| cycles of the block | 999,704,798,732 | `3.4837·10⁻¹³`: the block's 1,434 logical qubits at the paper's fit for a logical cycle of one logical qubit, `3.89·10⁻¹⁵`, over its 16 cycles | 0.3483 |
| logical measurements and `\|Y+⟩` preparations of the `.qppm` | 189,119,054,885 | `6.06·10⁻¹⁴`: one logical cycle of each layer | 0.0115 |
| `\|Y+⟩` states from a factory | 5,576,140,721 | `9.43·10⁻¹³` | 0.0053 |
| `\|CCZ⟩` states | 824,213,094 | `2.02·10⁻¹³` | 0.0002 |
| `\|T⟩` states of the `.qppm` | 2,071 | `10⁻⁷` (Gidney 2025's; the paper states none) | 0.0002 |

The listing's rounds are longer than a microsecond. With the rounds it runs, 302,940,848,101 of the block
(3,300 ns each) and 714,074,856,237 of each repetition block (1,400 ns), the first two lines are 0.9568 and
0.1055 and `Λ ≤ 1.0795`: at least 0.0424 a run and at most 23.59 runs (`ldpc_budget_rounds`,
`ldpc_success_at_point_rounds`). Over the paper's shot of 28,227,082,456 cycles the same blocks give
`Λ ≤ 0.0648` (`ldpc_budget_paper_time`). The program has 1,379 wires in the block, which is charged whole, as
the paper charges it. The covering chains, the ports and the buffers are not counted as wires; the paper
states no rate for one access to the block.

## What the listing does not model

| Not modelled | In the listing |
|---|---|
| The block's round of 1 µs | 3.3 µs: our schedule of its 3,611 checks of weight at most 4. 302.9·10⁹ rounds a run |
| Every register in the block | 1,379 of the program's 1,686 wires are on the block; the accumulator, the residue, the helper, the address and the product wires are repetition blocks, so the residue arithmetic and the lookups of ComputeResidue have no access to the block, and the paper's Z-basis measurements and register moves (9.8% of its shot) have a counterpart only for the exponent and the register |
| Several accesses to the block in one step | each cover is followed by 16 rounds of the whole block and its decode, and the covers of one cell run one after the other; the paper measures several X-parities in one lattice-surgery step |
| The overlap rule beyond the check's reading | `cover-overlap` accepts the schedule under its reading: every covered block, a repetition block under a fresh one included; a cover alive from the start of its request to the end of its last readout; two rows that are not numbers in their unit never told apart, so such covers are accepted only one after the other. The VM does not see the rule: it checks that no qubit is used twice at one time |
| A preparation of `\|+⟩` on a qubit of the block | each of the exponent's 1,280 Hadamards is three `\|Y+⟩` rotations; the middle one measures the qubit's heavy operator (weight 16 or 17) with a port through one check qubit, 16 rounds, no claimed distance |
| The access and routing zones | an allowance of the machine's qubit count; no zone, no geometry, no routing code |
| A fault distance | none is claimed for a merge, a cover or the block's rounds; no decoder of the block is specified, the machine gives it one decoder and the reaction time the paper states |
| The phase gradient in a cat qubit's operations | its rotations hold `CZ` and, through the Y ladder of the block, `CY` gates, which a cat qubit does not have (finding A17); 146,800 executions of each |
| A proof of the lowering | the encoded stage is lowered from the cat-form stage `AliceBobLdpcCat.qppm`, which Lean proves to be the pass chain's compilation of the source, to meet the program's row and to give the success bound a run of the fault budget section above (finding A19); a layout of two codes is lowered by the pass chain, whose Lean statement for such a layout is not written; the Lean reader of encoded stages reads none of the audits' installed encoded stages, this one included |
| The paper's skew-tree lookup and narrower add-backs | the program's: 1,686 wires, 183 more Toffoli gates a prime ([guide](../../../README.md)) |

## Reproduce

From the repository root, with the compiler and the VM built and `nexpr_canon` present. `join DIR FILE` is
`python3 scripts/program_sources.py join DIR FILE`.

```sh
A=FormalRV/Audit/AliceBob; B=compiler/_build/default; P=$A/Resource/Inputs/Standard_ldpc_cat
$B/analysis/system_sensitivity/prepare_mapped_qppm.exe $A/AliceBobLdpc.prog --accx-open -o ldpc.qppm
$B/analysis/system_sensitivity/prepare_mapped_qppm.exe $A/AliceBobLdpcCat.prog --and-open -o ldpc.cat.qppm
{ cat $A/Resource/Inputs/RepetitionCat.codes; sed 1d $A/Resource/Inputs/LdpcCat.codes; } > ldpc.codes
$B/bin/prepare_qec.exe ldpc.cat.qppm --code RepCat13 --distance 13 --codes-from ldpc.codes \
  --layout $P/AliceBobLdpc.layout $(cat $A/Resource/Inputs/Instance/spec.args) --requires --closed-program \
  --point $A/Resource/Inputs/Instance/rsa2048.inputs --opt synth-rotations --opt grid-layers \
  --opt read-frames --opt reset-read --opt reset-read-linear --opt fuse-toffoli --opt fuse-ccz \
  --opt fuse-cx-pair --opt fuse-cx --opt cover-gates --opt cover-fanout --opt transversal-cx \
  --opt dead-port-read --opt clone-by-value --opt literal-choices --opt shape-copies --opt site-bounds \
  -o ldpc.qec
$B/bin/qec_sys_staged.exe ldpc.qec --machine $P/AliceBobLdpc.machine --maintenance background \
  --point $A/Resource/Inputs/Instance/rsa2048.inputs \
  --opt pack-calls,late-items,pipeline-loops,colour-rounds,parallel-decode,layered-rounds,factory-holds,derive-contracts,cat-gates,cat-rotations-outside,pack-loops,case-windows,min-arms,cover-overlap \
  --report ldpc.report.json -o ldpc.sysprog
$B/bin/gate_alphabet.exe ldpc.sysprog --cat    # exit 1: the rotation items' CZ and their ladder's CY
OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
  ftq_vm/ocaml/_build/default/resource_vm.exe $P/AliceBobLdpc.sysprog --json --validate-resources \
  --require-specs --provenance --machine $P/AliceBobLdpc.machine \
  --inputs $A/Resource/Inputs/Instance/rsa2048.inputs
```

`ldpc.qppm`, `ldpc.cat.qppm`, `ldpc.qec` and `ldpc.sysprog` are the joined texts of `AliceBobLdpc.qppm/`,
`AliceBobLdpcCat.qppm/`, `AliceBobLdpc.qec/` and `AliceBobLdpc.sysprog/`; `prepare_qec ldpc.qppm --opt cat-cells`
with the other options as above writes the same `ldpc.qec`. `OCAMLRUNPARAM=o=40` before the two compilers lowers their memory and leaves the
output as it is. The staged compiler prints the `cover-overlap` line of the table above; without that option
it writes the same listing.
