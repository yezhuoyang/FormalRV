# Quantified call contracts and checked small programs

## Nested example and independent audit

`Examples/GadgetServices/quantified_nested.sysprog` contains a wrapper calling two batches of
lengths `n` and `m`. Each batch loops over explicit ancilla allocation, an opaque pulse call and
explicit release. Its witness `(3,2,700)` has 15 operations, a physical and reserved peak of two
qubits, and completion at 5700 ns.

`quantified_nested_zero.sysprog` removes the launch delay. These are authored small
SysProg fixtures, not outputs newly produced by OCaml in this increment.

The cases of `ftq_vm/ocaml/test/cases/quantified_nested.cases` vary both batch counts and epochs,
including empty batches and 1002 iterations. The resource VM refuses leaked ancillas despite
spare capacity (`ANCILLA_LEAK`), a parent ending before a child returns (`CALL_SPAN`) and
insufficient preparation bandwidth (`CAPACITY_NOT_ADMITTED`). Overlapping batches borrowing the
same data qubit despite nonoverlapping internal H gates are refused by the Python VM
(`CALL_OWNERSHIP`); the resource VM validates that listing and counts nothing for it in
`protocol_findings`, one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Symbolic mixed-batch composition

`CallMemoryIterations` composes local opaque-memory transitions for arbitrary loop lengths.
Call IDs use exact prefix action counts, including iterations with different action counts.
The proof establishes equality with the canonical stable event sort; it does not assume that
concatenation silently renumbers calls. Its current ordering premise requires each raw local
event chunk to be chronological and earlier chunks to precede later chunks in time/rank order.

The independent VM tests also reject a release at 999 ns and a machine whose preparation
latency is increased to 1001 ns without changing the batch schedule. The existing small examples
continue to exercise decoder, routing, classical communication, factory and other machine limits.

## Input-to-output proof boundary

The existing independent `ArtifactRead` reader now supports direct extraction from a declared
data family as well as merged-block extraction. Undeclared extraction families fail. The printer's
optional resource-count trailer may be absent; when present, it is still checked completely.
Existing guarded and declared-code reader controls still pass.

This does not establish universal OCaml QEC/SSA refinement or full scheduled quantum-channel
correctness. The OCaml pipeline still runs R2 on R1's in-memory QEC AST.
