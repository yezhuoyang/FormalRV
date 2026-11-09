# Jacinto 2026: machine and parameter inputs

[Back to resource findings](../README.md)

These inputs are the system listing's point for the paper's **monolithic** reference column
(`tab:resource`, first column), [PaperPoint](../Reports/PaperPoint/)
([Validation.md](../Reports/Validation.md#system-listing-and-vm-verdict)): one surface-code processor
at `d = 35`, `w_e = w_m = 5`, `c_pad = 28`, factory 4. They are not a model of the distributed
architecture, which has no FormalRV representation.

## `monolithic.inputs`

The parameter point of [Jacinto2026.prog](../../Jacinto2026.prog/sources): `n = 2048`, `c_pad = 28`
(`jL = 2076`), `w_e = w_m = 5`, the Ekerå–Håstad exponent split `ehM = 1023`, `ehL = 1003`
(`n_e = 3029`, from the author code), 606 exponent windows and 416 multiplicand windows per
product-addition (`numFullExp = 605` and `numFullMul = 415` of them full). The register bases give
8,280 logical qubits. `N`, `g`, `gInv` and the
rotation-synthesis tables are GE2021's execution inputs (the RSA-2048 challenge modulus); `Ninv` is
`N⁻¹ mod 2^jL`. The lookup table `T` is declared by its bound only (`bound[size, 0, N − 1]`), as for
GE2021: the VM checks resources, not table values. So are the coset round constants
`KC[r] = 2^r·N mod 2^jL` and `KCbar[r] = 2^jL − KC[r]` (`bound[28, 1, 2^jL − 1]`, the 28 rounds),
whose bits control gates of the coset initialiser: the VM charges each such gate as present.

## `monolithic.machine`

| Field | Value | Source |
|---|---|---|
| `qubits` | 32,040,090 | `tab:resource`, monolithic column; the author code's `proc_qubits_monolythic` |
| `factories` | 2 | App. K: two CCZ factories |
| `spec factory_ccz` | workspace 70,317 qubits, latency 109,300 ns | `tab: factories`, factory 4: 69,716 qubits and 109.3 code cycles at `t_c = 1 µs`; plus the author code's routing extension (70,316.5 per factory, rounded up) |
| `spec factory` (`|T⟩`) | same footprint and latency | **Assumption.** The paper costs no `|T⟩` states: it neglects the semi-classical QFT, whose rotations the compiled program synthesises. The `|T⟩` factory is declared equal to the CCZ one. |
| `gate1q_ns`, `gate2q_ns`, `measure_ns`, `reset_ns` | 25, 50, 475, 250 | **Chosen** for a 1,000 ns syndrome round (`t_c = 1 µs`, Resource_estimation l.22), on the inference that the derived round is reset + 3 single-qubit gates + 4 two-qubit gates + measurement, which gives GE2021's recorded 1,075 ns from its 25, 50, 550, 250. Only the measurement time differs from GE2021. Confirmed: the VM's verdict on the small-point listing, compiled with these times, reports a maintenance round of 1,000 ns. |
| `decoder_latency_ns` | 10,000 | `t_r = 10 µs`, stated only in the author code (`LowLevelOpts(tr=10e-6)`) |
| `magic_state_latency_ns` | 109,300 | factory 4's 109.3 cycles |
| `route_latency_ns`, `pauli_frame_update_ns`, `decoder_window_rounds` | 100, 40, 10 | GE2021's paper machine; the paper does not model them |
| `decoders`, `decoder_bandwidth`, `classical_data_bandwidth`, `qubit_routing_bandwidth`, `ancilla_bandwidth`, `max_parallel_gates` | 100,000; 100,000 bits/µs; 10⁸ bits/µs; 10⁸ qubits/µs; 10⁸ qubits/µs; 16,020,045 | **Non-binding.** The paper has no decoder, bandwidth or parallelism limits; these values are large enough not to constrain the schedule. `max_parallel_gates` is half the qubit count. |
| factory `gates`, `decoders`, `classical_data_bandwidth`, `qubit_routing_bandwidth` | 35,159; 1; 35,159 bits/µs; output qubits per µs | **Assumption**: half the workspace for gates and one syndrome bit per gate per µs; the paper does not state them |

The paper's serial cost model (13d + t_r per Toffoli, 4d per CNOT, App. I–J) is not an input: the
VM would schedule the compiled program on this machine, so its runtime would answer a different question
from the paper's estimate.

## Closure inputs (feature closure, 2026)

- [`Closure_services/`](Closure_services/): service models for the feature closure's evaluators.
- [`Closure_premise/`](Closure_premise/README.md): the inventory of the paper's undemonstrated claims for the gap attribution (3 November 2026), with the machine for the one class-(c) claim (fix-ups at their expectation, `spec premise.expected_fixup`) and the A run on it: 17.219 d, `conditional_on_premises`, never a figure of record.
- [`Counterfactual_ready_magic/`](Counterfactual_ready_magic/README.md): magic states ready within a round.
