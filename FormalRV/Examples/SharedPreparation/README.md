# Shared preparation controls

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Eight listings retain their allocation/extraction loops and
call the shared extraction gadget. They cover Steane and distance-3 surface codes
on four explicit machines. All gadget and program resource clauses are printed
in each SysProg file. The program lower bounds are derived from routing work and
the collective block release, independently of the chosen timestamps.

| Code | Machine change | VM peak qubits | VM completion (ns) |
|---|---|---:|---:|
| Steane | Baseline | 13 | 60,400 |
| Steane | Ancilla bandwidth 2 → 1 qubits/us | 12 | 63,400 |
| Steane | Routing bandwidth 5 → 2 qubits/us | 13 | 101,200 |
| Steane | Decoder latency 2,000 → 5,000 ns | 13 | 61,400 |
| Surface-3 | Baseline | 17 | 57,900 |
| Surface-3 | Ancilla bandwidth 2 → 1 qubits/us | 15 | 63,100 |
| Surface-3 | Routing bandwidth 5 → 2 qubits/us | 17 | 100,500 |
| Surface-3 | Decoder latency 2,000 → 5,000 ns | 17 | 58,900 |

For the surface baseline, hand calculation gives 5,000 ns to prepare nine qubits,
12,600 ns for the sequential Clifford encoder including ten two-qubit routes,
three 12,100-ns extraction calls, and two 2,000-ns decoder jobs: 57,900 ns total.
The final nine-qubit release requires at least nine live qubits. Slower decoding
fits all three rounds in one input batch, so its net runtime increase is only 1,000 ns.

The authored `runtime_min` is a property of the program, not of one compiler's
encoder. The source says only `prepare |Y+>`, so the encoder is the compiler's
choice. Every block qubit lies in a stabilizer of weight at least 2, so any encoder
applies a two-qubit gate to each of the n block qubits, and every two-qubit gate
is routed. That gives at least n routed sites, whatever the circuit. With the
extraction rounds' corridors the floor is `(rounds * check sites + n) * 1000 /
bandwidth`:

| Code | Bandwidth | Floor (ns) | Routing work of the listing (ns) |
|---|---:|---:|---:|
| Steane | 5 | `(3*30 + 7)*1000/5` = 19,400 | 22,400 |
| Steane | 2 | `(3*48 + 7)*1000/2` = 75,500 | 83,000 |
| Surface-3 | 5 | `(3*32 + 9)*1000/5` = 21,000 | 23,200 |
| Surface-3 | 2 | `(3*48 + 9)*1000/2` = 76,500 | 82,000 |

The encoder of the listings routes 2 sites per CNOT. An encoder that routes fan-out
corridors needs less, so the routing work of a listing is not a bound of the program.

No Lean module checks the files of this folder.

The resource VM validates all eight files with the peaks and completion times of
the first table (cases of `ftq_vm/ocaml/test/cases/shared_preparation_controls.cases`,
as the controls that follow). On the surface baseline it refuses a machine one unit
short in qubits, gate slots, decoders or any of the three bandwidths
(`CAPACITY_NOT_ADMITTED`). It validates the
baseline without its decode statement and counts 24 bits in the report-only finding
`syndrome_never_decoded` of `protocol_findings`. It validates the distance-27
listing `../GE2021PreparationShared/input.sysprog` at 1,358 qubits and 11,396,320 ns,
and with a declared private frame one qubit short (`private_qubits: 628 total`) it
validates the same figures and counts nothing. Both rules are
among those listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
