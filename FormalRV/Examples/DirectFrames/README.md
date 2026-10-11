# Source-linked unconditional frame lowering

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These files come from the actual R1/R2 implementation in `compiler/test/direct_frames.ml`.
Each program invokes `flip` on two disjoint blocks, concurrently. Machine and authored
system contracts are supplied before scheduling, with explicit units throughout.

| Example | Declared code / operator | Peak physical qubits | Concrete completion |
|---|---|---:|---:|
| steane_x | Steane X | 14 | 50 ns |
| steane_y | Steane Y | 14 | 125 ns |
| five_y | Five-qubit Y | 10 | 80 ns |
| negative_x | Steane with negative logical X representative | 14 | 75 ns |

For each row, the Lean proof also gives the same time and initial-data qubit count as
lower bounds for every admitted schedule of the same instructions. Thus these small
parallel schedules attain their bounds; this does not assert global scheduler optimality.

[DirectFrame.lean](../../Compile/System/Physical/DirectFrame.lean) validates the complete local source spine and emitted operation,
the declared code, selected logical representative, physical addresses and Pauli annotations.
Its theorem proves equality of their density-matrix actions; a global Pauli phase cancels
in this action. It does not erase stabilizer signs during syndrome extraction. Adaptive
frames, arbitrary products, code encoding isometries and noisy physical execution remain
separate obligations.

Each Lean example reads its actual QEC and SysProg text. Resource certificates use the
canonical command, every service axis, source-call ownership/completion, and parameter
scope. `WholeTraceSSA` additionally checks all allocation and classical-write identities,
including factory workspace and retired identities. Its sorted checker is sound and
complete for identity uniqueness on any supplied trace and valuation; this is **not** a
proof that every OCaml lowering accepts for every parameter valuation.

Parsed QEC data is cached by the shared `ArtifactReflection` command, also used by the
existing readout proof. The kernel checks an exact rendering back to the source text;
these fixtures omit only the renderer's final derived instruction-count summary.
The parsing command itself is not trusted as a proof. SSA uniqueness is also proved
invariant under permutation and timestamp replacement; resource admission must still
be checked independently after any schedule change.

`Controls.lean` tests wrong/missing Pauli annotations, wrong placement, extra operations,
hidden records, reuse after release, workspace aliasing, duplicate record writes, and
distinct classical namespaces. `ftq_vm/ocaml/test/cases/direct_frames.cases` independently checks the
hand arithmetic and rejects changed latency, insufficient qubits and shared gadget inputs.
These pure frame examples intentionally have zero service demand; the existing machine
sensitivity examples and VM suite exercise gates, decoding, factories and all bandwidths.

## Relationship to paper audits

These frame regressions establish their local machine and protocol obligations.
Earlier paper snapshots used provisional machine inputs and an unproved 97-day
trial budget; those migration checks are historical, not the present audit status.
Use the [paper audit pages](../../Audit/README.md) for current programs, complete
machine inputs and validation gaps. Passing a frame example does not establish
a full-paper resource theorem or a universal QEC-to-system compiler theorem.

## Validation record

The four frame certificates and all controls pass Lean's proof gates with standard axioms only.
The existing signed-extraction and readout semantic-boundary regressions also pass after the
shared reflection and mandatory SSA changes. `direct-controls-final.log` (3809 jobs) and
`readout-reflected-final.log` (3840 jobs), under `compiler/_scratch/resource-review`, record
the successful builds. The complete text VM suite passes 228 tests; six real compiler-driver
tests cover explicit/sibling inputs, regeneration, malformed units, and understated bounds.
`DIRECT_FRAME_REPRODUCED.json` records 16 byte-for-byte reproduced QEC, SysProg, machine and
contract artifacts. The paper migration is idempotent and its final strict refusals are in
`PAPER_SPEC_READINESS_FINAL.json`.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.DirectFrames.Controls
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
