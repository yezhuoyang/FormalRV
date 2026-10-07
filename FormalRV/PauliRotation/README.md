# Pauli rotations: algebra before physical scheduling

This layer expresses operations as rotations about Pauli products. Commuting products expose legal rearrangements; lowering turns the selected rotations into measurement gadgets.

## A small example

For commuting $`P,Q`$, $`e^{-i\alpha P}e^{-i\beta Q}=e^{-i\beta Q}e^{-i\alpha P}`$. This permits a semantic reordering, but two operations can still compete for physical qubits or a factory.

Use [Compiler](Compiler/README.md) for lowering and [Gadgets](Gadgets/README.md) for arithmetic instances. Logical layer depth is not machine runtime.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Gadgets.lean](Gadgets.lean)
- [Syntax.lean](Syntax.lean)

Related guides: [Compiler](Compiler/README.md), [Gadgets](Gadgets/README.md).
