# GidneyEkera2021: Logical/Gadgets

[Back to resource index](../../README.md)

These modules count the source program compositionally: leaf costs combine through calls, branches and loops.

**Example:** `k` sequential calls with a bound of `c` logical operations each contribute at most `k*c`. This count alone determines neither physical qubits nor elapsed time.

The closed-form counts of the shared gadgets' calls that read no program (`hadamardsCost`, the unlookup,
phase-up and lookup-addition counts of `Chain`, the loop counts of `Loops/`) are in
[SharedGadgets/Resource/Logical/Gadgets](../../../../SharedGadgets/Resource/Logical/Gadgets/README.md); the
modules here prove that the parsed `resource` lines equal them.

- [Bindings](Bindings.lean)
- [Chain](Chain.lean)
- [Chain/PhaseupChain](Chain/PhaseupChain.lean)
- [Composites](Composites.lean)
- [Leaves](Leaves.lean)
- [Loops](Loops.lean)
- [Program](Program.lean)
