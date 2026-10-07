# Modular multiplication

The multiplier composes controlled modular additions and cleans the auxiliary register using a modular inverse.

## A small example

For N=15,a=7, an inverse is 13 because $`7\cdot13\equiv1\pmod{15}`$. On input x=2 the target value is 14. The inverse relation supports cleanup in the in-place construction.

Range, inverse and encoding hypotheses are required. This arithmetic component alone is not the paper's optimized multiplier or physical resource result.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ModMultDef.lean](ModMultDef.lean)
- [ModMultCorrectness.lean](ModMultCorrectness.lean)
- [ModMultResource.lean](ModMultResource.lean)
- [Internal/AccumulatorRange.lean](Internal/AccumulatorRange.lean)

Related guides: [diagrams](diagrams/README.md).
