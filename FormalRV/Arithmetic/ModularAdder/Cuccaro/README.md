# Cuccaro-based modular addition

This is the modular add-constant implementation used by the SQIR-style multiplier in this repository.

## A small example

Assuming $`0\le x,a<N`$, the target is $`(x+a)\bmod N`$. For x=5,a=3,N=7 it is 1; for x=1 with the same parameters it is 4. Both branches must clean the comparison flag.

The register layout and arithmetic preconditions are part of the theorem, not optional conventions.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Def.lean](Def.lean)
- [Correctness.lean](Correctness.lean)
- [Resource.lean](Resource.lean)
- [TimeCount.lean](TimeCount.lean)
