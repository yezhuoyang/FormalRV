# Modular exponentiation

Exponentiation composes controlled multiplication by successive powers of the base.

## A small example

Write $`e=\sum_i e_i2^i`$. Starting at 1, multiply by $`a^{2^i}\bmod N`$ when $`e_i=1`$. For a=7,N=15,e=3 the result is 13.

The proof must preserve the exponent register and clean multiplication workspace. Its callers still need the correct oracle layout and resource composition.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ModExpDef.lean](ModExpDef.lean)
- [ModExpCorrectness.lean](ModExpCorrectness.lean)
- [ModExpResource.lean](ModExpResource.lean)
