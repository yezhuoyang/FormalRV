# Contracts: separate the obligation from its implementation

A contract states what an implementation must establish: state transformation, placement, cleanup, resources and any approximation error. A caller consumes proved contracts instead of repeating a callee proof.

## A small example

For distinct registers, an adder contract has the shape $`\{|a,b,0\rangle\}\;\mathrm{ADD}\;\{|a,a+b\bmod 2^n,0\rangle\}`$. A resource field adds a separate bound such as $`T(\mathrm{ADD})\le B(n)`$. Neither obligation implies the other.

An interface record is not evidence that a particular paper implementation meets it. Follow the implementation witnesses and their hypotheses in the reference below.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Obligation.lean](Obligation.lean)
- [Transfer.lean](Transfer.lean)
- [Instances/GateIR.lean](Instances/GateIR.lean)
- [Instances/CircSyntax.lean](Instances/CircSyntax.lean)
- [Instances/CircIR.lean](Instances/CircIR.lean)
