# Vanilla Shor: semantic reference

[Three paper audits](../../README.md) · [Resource obligations](../Resource/README.md)

This is the textbook reference against which the optimized paper programs can be understood. It is a separate program, not a substitute implementation for a missing paper workload.

The proof chain grows from addition to modular multiplication, then modular exponentiation and readout. At each call boundary, the caller must establish the next routine's precondition and keep its workspace clean.

| Topic | Entry |
|---|---|
| Addition | [Adder proof](Arithmetic/Adders/README.md) |
| Program composition | [Contract chain](Composition/README.md) |
| Parameter/layout requirements | [Contracts](Contracts/README.md) |
| Final classical event | [Outcomes](Readout/Outcomes/README.md) |

[Chain method](Reports/CHAIN_METHOD.md) and [tutorial](Reports/TUTORIAL.md) explain the development. They are historical guides; the current theorem statements specify the actual hypotheses. List the default Hoare target's source bindings with `python scripts/build/build_hoare.py --list` from the repository root.
