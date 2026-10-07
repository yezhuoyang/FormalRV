# Modular addition

The two implementations use different base adders while sharing the add, compare, conditional reduction and cleanup structure.

## A small example

For N=7, x=5 and a=3, adding gives 8 and reduction gives 1. The internal comparison flag must end in its promised state, rather than retaining information about the branch.

[Cuccaro](Cuccaro/README.md) feeds the verified multiplier path. [Gidney](Gidney/README.md) is a separate implementation; [subtract/fixup](GidneySubtractFixup/README.md) models a different paper construction.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Cuccaro.lean](Cuccaro.lean)
- [Gidney.lean](Gidney.lean)

Related guides: [Cuccaro](Cuccaro/README.md), [Gidney](Gidney/README.md), [GidneySubtractFixup](GidneySubtractFixup/README.md).
