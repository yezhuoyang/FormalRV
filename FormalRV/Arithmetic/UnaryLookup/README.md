# QROM lookup

A lookup XORs the addressed table row into an output register, keeping the address available to the caller.

## A small example

For T=[3,5,1,6], address 1 and an initially zero output give $`|1,0\rangle\mapsto|1,5\rangle`$. For a nonzero output y the contract is $`|a,y\rangle\mapsto|a,y\oplus T[a]\rangle`$.

The unary-iteration and Gray-code variants have separate constructions and counts. Measurement-based unlookup also needs its phase-correction argument.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [UnaryLookupDefinitions.lean](UnaryLookupDefinitions.lean)
- [UnaryLookupGateDerivations.lean](UnaryLookupGateDerivations.lean)
- [UnaryLookupIterationCorrectness.lean](UnaryLookupIterationCorrectness.lean)
- [UnaryLookupGrayCode.lean](UnaryLookupGrayCode.lean)
