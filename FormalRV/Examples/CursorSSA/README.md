# Local SSA certificates for varying nested calls

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

No Lean module checks the files of this folder.

## Actual artifacts and independent observations

| Artifact | Historical ancilla / c / syndrome identities | Live qubit peak | Finish (ns) |
| --- | --- | --- | --- |
| CallProjection/parallel | 3 / 0 / 0 | 8 | 500 |
| CallProjection/serial | 3 / 0 / 0 | 7 | 1,000 |
| CallProjection/nested | 3 / 0 / 0 | 8 | 500 |
| ExtractionSequence/three | 16 / 0 / 16 | 6 | 77,880 |
| ExtractionSequence/traffic | 16 / 0 / 16 | 6 | 55,160 |
| ExtractionSequence/nested-steane | 24 / 0 / 24 | 8 | 96,560 |

The allocation calls use five persistent data qubits and private widths one and two.
Their opaque preparation reservations require 8 qubits/us in parallel, versus 4 in
series. The first two outputs have identical QEC sources but different machine bandwidths.
The extraction pair changes classical bandwidth from 2 to 3 bits/us, permitting decoding
to overlap later extraction. Steane additionally changes decoder count, gate/reset/route/
measurement/decoder latencies, and routing/ancilla bandwidths. The linked example READMEs
give the hand calculations and the existing machine-capacity rejection controls.

A new VM regression rejects reusing the first allocation call's retired name in the second,
sequential call, with `SSA_REALLOCATION` at 500 ns.

The six complete executions and that control are cases of
`ftq_vm/ocaml/test/cases/cursor_ssa.cases`.
