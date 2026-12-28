# CainXu2026: Logical/Gadgets

[Back to resource index](../../README.md)

These modules count the source program compositionally: leaf costs combine through calls, branches and loops.

**Example:** `k` sequential calls with a bound of `c` logical operations each contribute at most `k*c`. This count alone determines neither physical qubits nor elapsed time.

- [Bindings](Bindings.lean)
- [Composites](Composites.lean)
- [Leaves](Leaves.lean)
- [Loops](Loops.lean)
- [MulSigma](MulSigma.lean)
- [MulSigma/CostWitnesses](MulSigma/CostWitnesses.lean)
- [Program](Program.lean)
