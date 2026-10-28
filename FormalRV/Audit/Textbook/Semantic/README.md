# Textbook Shor: semantic reference

[Guide](../README.md) · [Three paper audits](../../README.md) · [Resource findings](../Resource/README.md)

This is the textbook reference against which the optimized paper programs can be understood. It is a separate program, not a substitute implementation for a missing paper workload. The proofs bind [`Shor.prog`](../../../Examples/Shor/Shor.prog); the audit's [`Textbook.prog`](../Textbook.prog) is a `use` of that source under the distance-27 surface code, and its logical-measurement stage differs from the stored `Shor.qppm` in two header lines only.

The proof chain grows from addition to modular multiplication, then modular exponentiation and readout. At each call boundary, the caller must establish the next routine's precondition and keep its workspace clean.

| Topic | Entry |
|---|---|
| Addition | [Adder proof](Arithmetic/Adders/README.md) |
| Program composition | [Contract chain](Composition/README.md) |
| Parameter/layout requirements | [Contracts](Contracts/README.md) |
| Final classical event | [Outcomes](Readout/Outcomes/README.md) |
| The compiled stage and its printed rows | [Compilation](Compilation/README.md) |

[Chain method](Reports/CHAIN_METHOD.md) and [tutorial](Reports/TUTORIAL.md) explain the development. They are historical guides; the current theorem statements specify the actual hypotheses. List the default Hoare target's source bindings with `python3 scripts/build/build_hoare.py --list` from the repository root.
