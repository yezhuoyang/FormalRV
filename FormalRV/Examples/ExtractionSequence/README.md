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

`Three.lean` and `Traffic.lean` invoke the same certification command with the four original
input/output paths. It proves machine/specification agreement, QEC source-text association,
local quantum validation, exact decoder inputs and completion dependencies, extraction
ordering, local storage bands, and the existing full resource/ownership/SSA certificates.

`ExtractionSequence` infers candidate regions from the source scratch and syndrome bands.
Acceptance independently requires exact coverage of both projections of the actual trace:
every decoder and every other operation. An unexpected operation cannot disappear during
candidate inference. Each local region uses the existing `SignedExtraction` verifier.
The general composition theorem reuses those local proofs for arbitrary region counts and
varying rounds, retaining the ordered signed measurement instrument for all outcomes and
input density matrices. Independent decoding can overlap later extraction; no proof step
pretends the whole extraction/decode pair is an atomic gadget call.

`ExtractionSequenceSSA` proves that regrouping the exact output into local regions is only
a permutation. It then reuses the canonical `WholeTraceSSA.flatMap_checked` and
`reordered_checked` rules. Local histories and disjoint identity frames suffice for global
SSA, including historical allocations and workspace identities. `Controls.lean` exercises
this path on the overlapping schedule, alongside quantum and coverage rejection controls.

The cases of `ftq_vm/ocaml/test/cases/extraction_sequence.cases` compare the hand calculations:
the resource VM refuses insufficient qubits, gate/decoder capacity and routing/ancilla/classical
bandwidth (`CAPACITY_NOT_ADMITTED`), and increased active latencies (`QUBIT_BUSY`, once
`CAPACITY_NOT_ADMITTED`). A decoder redirected to a future syndrome region is refused by the
Python VM (`RECORD_NOT_READY`); the resource VM validates that listing and counts it in
`protocol_findings` (`read_unwritten` 4, `syndrome_never_decoded` 4), one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. They are executable audits, not quantum
or compiler-correctness proofs.

The sequence validator accepts sequential extraction/decode pairs on one data block.
The `ExtractionLoops` adapter additionally validates nested scalar loops before applying
that validator, as described below. Arbitrary source calls, guards, and other lowering
branches remain outside this certificate. The
quantum theorem is the existing ideal recognized-word instrument; physical noise correction
and backend implementation contracts are separate. The command still materializes finite
examples, while its composition theorems have no fixed size bound. Proving all OCaml branches,
full parameterized source traversal, and the executable/parser connection remains necessary for
universal compiler correctness.

Regenerate with `compiler/test/extraction_sequence.exe <machine> <output-base>`. The fixture
generator hand-counts the code's circuits and supplies the contracts before compilation.

Validation on 2026-09-10: the final Lean build of `ExtractionSequence.Controls` and
`PaperExtraction.Signed.InputControls` passed, including both sequence certificates and the
older single-region command. Every new proof passed `#verify_clean` with standard axioms only.
The independent VM suite passed 239 tests; the expanded active-latency controls also passed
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

`ExtractionLoops.Executes` states the restricted source control-flow semantics directly:
skip, a grounded extraction/decode leaf, sequence, or a range whose every iteration has
its own derivation in the bound environment. Bounds are evaluated in the enclosing scope.
Theorems `expand_sound`, `expand_complete`, and `executes_unique` establish the correspondence
with the automatic source traversal. `range_of_local` composes a proof for an arbitrary
iteration without enumerating parameter values. `checked_source` connects the original tree
to exactly the request list whose physical circuits and decoder inputs are certified.
The source text remains associated with the original loop tree, not a replacement flat file.
Grounding also closes parent-factor scope metadata at depth zero. Keeping the original loop
depth caused the first actual nested certificates to fail source binding, even though their VM
resource audits passed. `factor_meaning` proves that this closure preserves the family, evaluated
patch/logical address, and Pauli axis for every environment; it is not a weakened binding check.

The existing command now emits `qec_expansion_checked`, `qec_control_flow`, and
`qec_source_regions` alongside the existing quantum/resource/SSA certificates. `LoopControls`
checks nonzero bounds, shadowing, restored caller bindings, descending ranges, missing/extra
iterations, and explicit refusal of unhandled calls, guards, and table expressions.
This scalar evaluator does not claim table support through a default empty array environment.

Regenerate with `compiler/test/extraction_loops.exe <machine> <output-base> [--steane]`.
The resource VM validates the three output files at the peaks and finish times of the table
(`ftq_vm/ocaml/test/cases/extraction_loops.cases`).
The small-example command still materializes finite source and target traces. A complete
theorem about the OCaml executable, arbitrary source calls/guards and physical ancilla
renaming, universal SSA preservation, and parser refinement remains open. The loop traversal
theorems do not by themselves close those boundaries or establish paper-scale proof synthesis.

Final nested-loop validation on 2026-09-10: the Lean build of `ExtractionSequence.LoopControls`,
`ExtractionSequence.Controls`, and `PaperExtraction.Signed.InputControls` passed (3,827 jobs).
All three nested certificates, both earlier sequence certificates, the old single-region
certificate, eight generic loop/grounding proof gates, and twelve new loop controls passed.
The quantified iteration-count control uses the local composition rule for arbitrary `base`
and `count`. The independent VM suite passed all 246 tests, including seven nested-loop tests.
All twelve regenerated QEC/machine/specification/SysProg artifacts matched the saved files
byte for byte, and all three saved VM audit hashes matched their actual outputs.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.ExtractionSequence.Controls
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
