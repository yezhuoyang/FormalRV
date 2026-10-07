# In-place windowed coset multiplication

This directory retains design notes and gate-reversibility infrastructure for the two-register construction. The former full capstone modules are absent; the current paper audit is the source of implementation status.

## A small example

The ideal arithmetic pattern is b←b+ka, then a←a−k⁻¹b. With clean b and a valid modular inverse, the old value can be cleared. A finite coset/runway representation requires the additional deviation bounds.

Do not replace the approximate encoded-permutation contract by exact clearing on every finite basis state. The theorem's off-bad conditions and mass bounds are essential.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Gate/Def/GateReversible.lean](Gate/Def/GateReversible.lean)

Design notes: [two-register construction](GIDNEY_INPLACE_DESIGN.md), [coset multiplier](COSET_MULTIPLIER_DESIGN.md).
