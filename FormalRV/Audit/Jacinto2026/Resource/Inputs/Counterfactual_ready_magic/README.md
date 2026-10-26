# Counterfactual machine: magic states ready within a round

[Runtime attribution](../../Reports/RUNTIME_ATTRIBUTION.md) · [Inputs](../README.md)

The [monolithic machine](../monolithic.machine) with one change: `magic_state_latency_ns` and both
factory contracts' `latency` are 1,000 ns instead of 109,300 ns, so a `|CCZ>` or `|T>` request is
served within one syndrome round. It measures how much of the listing waits for factory states, which
the paper's cost model overlaps with the CCZ interaction. A latency of 1 ns is refused: a factory's
70,317-qubit workspace would then be requested at 70,317 qubits per ns, above the machine's ancilla
bandwidth.

| Item | Value |
|---|---|
| Recipe | the stored [Jacinto2026.qec](../../../Jacinto2026.qec/sources) (md5 `d3e2162f1804739f23d82426aca5cb99`), `qec_sys_staged` with the options of [Validation](../../Reports/Validation.md#system-listing-and-vm-verdict), `--machine monolithic.machine --point ../monolithic.inputs`; 1,031 s, 11.6 GB (2026-10-20). The stored `.qec` of 2026-10-21 (md5 `0930e6c5`, S-CCX-OPEN) holds the same operations in another order and gives the listing of record's figures unchanged; this point was not recompiled. |
| Listing | 11,960,428 bytes, md5 `6e212f651c1f099a1ba1ad97e9ac4c68` (not stored; the recipe regenerates it) |
| Program contract | 25,296,124 qubits, 2,916,615,090,839,606 ns = **33.76 d** (the listing of record: 37.21 d) |
| Step (`jcLookupAdd`) | 5,783,104,108 ns (6,367,732,178) |
| VM verdict | **`RESOURCE_VALIDATED`**, peak 22,786,922 qubits (as the listing of record), runtime 2,916,615,090,839,606 ns (the contract), 325,289 summary nodes, 999 cpu seconds, 12.6 GB (VM source `e2d72522`, `resource_vm LISTING --json --require-specs --machine monolithic.machine --inputs ../monolithic.inputs`, 2026-10-21); [vm.json](vm.json) |

[compile.report.json](compile.report.json) is the compiler's report, [vm.json](vm.json) the VM's verdict.
