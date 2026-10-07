# Subtract/fixup modular addition

This measured-arithmetic construction models modular addition by subtracting the complementary constant and correcting underflow.

## A small example

With N=7,a=3,x=5, compute x−(N−a)=1. With x=1 the same subtraction underflows; adding N back yields 4. The extended register and lookup fixup implement those cases coherently.

The value, cleanup, phase channel and Toffoli count are distinct proof obligations. Follow their individual endpoints below.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Def.lean](Def.lean)
