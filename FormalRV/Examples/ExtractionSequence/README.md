# Source-linked extraction sequences

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These are actual OCaml QEC-to-SysProg outputs for the five-qubit non-CSS code. The QEC
program contains three extraction/decode regions with round counts 1, 2, 1 and disjoint
scratch/syndrome bands [0,4), [4,12), [12,16). The compiler retains calls to its extraction
helper. No paper program is changed.

The two inputs differ only in shared classical bandwidth. Every parameter has an explicit
unit, and gadget and whole-program resource contracts are separate compiler inputs.

| Output | Classical bandwidth | Decoders | Live qubits | Scheduled finish |
| --- | --- | --- | --- | --- |
| `three.sysprog` | 2 bits/us | 1 total | 6 | 77,880 ns |
| `traffic.sysprog` | 3 bits/us | 1 total | 6 | 55,160 ns |

One round contains four resets, four H gates, sixteen controlled gates, four routes, and
four measurements. Its duration is
`4×400 + 4×30 + 16×75 + 4×1100 + 4×600 = 9,720 ns`.
Five data qubits and one live scratch qubit give the peak of six. Three decoder requests
each occupy 13,000 ns. At 2 bits/us, the helper's full classical reservation prevents
overlap with the decoder's 1 bit/us reservation. At 3 bits/us, decoder starts are 9,720,
29,160, and 42,160 ns. The final decoder finishes at 55,160 ns. The authored program upper
bound is 77,880 ns in both inputs; these observations do not claim optimality.

The cases of `ftq_vm/ocaml/test/cases/extraction_sequence.cases` compare the hand calculations:
the resource VM refuses insufficient qubits, gate/decoder capacity and routing/ancilla/classical
bandwidth (`CAPACITY_NOT_ADMITTED`), and increased active latencies (`QUBIT_BUSY`, once
`CAPACITY_NOT_ADMITTED`). A decoder redirected to a future syndrome region is refused by the
Python VM (`RECORD_NOT_READY`); the resource VM validates that listing and counts it in
`protocol_findings` (`read_unwritten` 4, `syndrome_never_decoded` 4), one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. They are executable audits, not quantum
or compiler-correctness proofs.

Regenerate with `compiler/tools/extraction_sequence.exe <machine> <output-base>`. The fixture
generator hand-counts the code's circuits and supplies the contracts before compilation.

Validation on 2026-09-10: the independent VM suite passed 239 tests; the expanded active-latency controls also passed
their final targeted run.

## Nested source loops

`nested.qec`, `nested-wide.qec`, and `nested-steane.qec` have an outer range `2 <= i < 4`
and an inner range `3 <= j < 5`. Each iteration extracts and decodes one round. Its explicit
scratch and syndrome band starts at `checks * (2*(i-2) + (j-3))`. The OCaml compiler receives
the machine and local/program contracts, and chooses the emitted schedule. All four output
extraction calls remain opaque resource reservations; each operates on the same data block,
so they cannot overlap. Decoder jobs may overlap them if their joint service use fits.

| Output | Code | Round duration | Decoders | Classical | Peak | Actual finish | Authored upper |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `nested.sysprog` | Five-qubit, non-CSS | 9,720 ns | 1 total | 2 bits/us | 6 qubits | 90,880 ns | 90,880 ns |
| `nested-wide.sysprog` | Five-qubit, non-CSS | 12,880 ns | 2 total | 4 bits/us | 6 qubits | 71,520 ns | 131,520 ns |
| `nested-steane.sysprog` | Steane, CSS | 19,140 ns | 2 total | 4 bits/us | 8 qubits | 96,560 ns | 156,560 ns |

The changed machine uses reset 500 ns, one-qubit gates 60 ns, two-qubit gates 90 ns,
measurement 800 ns, routing 1,500 ns, decoding 20,000 ns, routing bandwidth 4 qubits/us,
and ancilla bandwidth 2 qubits/us. These are explicit regression assumptions.
The five-qubit round is `4*500 + 4*60 + 16*90 + 4*1500 + 4*800 = 12880 ns`.
Steane has six weight-four checks, including three X checks, so its round is
`6*500 + 3*60 + 24*90 + 6*1500 + 6*800 = 19140 ns`.
Only one scratch qubit is live at a time. Decoder starts on these two schedules coincide
with each extraction's completion; the last decoder adds 20,000 ns to four round durations.
During two overlapping decoder jobs and a helper call, classical reservations sum to
`1 + 1 + 2 = 4 bits/us`. The VM rejects both a one-decoder machine and a 3 bits/us machine.
These are concrete schedule upper bounds and exact observations, not proofs of optimality.

Regenerate with `compiler/tools/extraction_loops.exe <machine> <output-base> [--steane]`.
The resource VM validates the three output files at the peaks and finish times of the table
(`ftq_vm/ocaml/test/cases/extraction_loops.cases`).

Final nested-loop validation on 2026-09-10: the independent VM suite passed all 246 tests, including seven nested-loop tests.
All twelve regenerated QEC/machine/specification/SysProg artifacts matched the saved files
byte for byte, and all three saved VM audit hashes matched their actual outputs.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
