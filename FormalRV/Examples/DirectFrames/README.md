# Source-linked unconditional frame lowering

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These files come from the actual R1/R2 implementation in `compiler/tools/direct_frames.ml`.
Each program invokes `flip` on two disjoint blocks, concurrently. Machine and authored
system contracts are supplied before scheduling, with explicit units throughout.

| Example | Declared code / operator | Peak physical qubits | Concrete completion |
|---|---|---:|---:|
| steane_x | Steane X | 14 | 50 ns |
| steane_y | Steane Y | 14 | 125 ns |
| five_y | Five-qubit Y | 10 | 80 ns |
| negative_x | Steane with negative logical X representative | 14 | 75 ns |

`WholeTraceSSA` checks all allocation and classical-write identities,
including factory workspace and retired identities. Its sorted checker is sound and
complete for identity uniqueness on any supplied trace and valuation; this is **not** a
proof that every OCaml lowering accepts for every parameter valuation.

SSA uniqueness is proved
invariant under permutation and timestamp replacement; resource admission must still
be checked independently after any schedule change.

`ftq_vm/ocaml/test/cases/direct_frames.cases` independently checks the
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

The complete text VM suite passes 228 tests; six real compiler-driver
tests cover explicit/sibling inputs, regeneration, malformed units, and understated bounds.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
