# Coherent preparation

[Coset.lean](Coset.lean) binds the parsed coset contract and derives its coherent action
from the existing GE2021 proof. It also composes the two preparations and the control
flip, retaining the first register's coherence through the second preparation.

The hypotheses state register separation, capacity, odd modulus, canonical inverse,
and coset range bounds. [Composition](../Composition/README.md) instantiates them from the source
contract and composes the recycled loop.
