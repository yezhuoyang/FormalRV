# GidneyEkera2021: Bindings

[Back to semantic index](../README.md)

These modules read the authored program and expose its parsed bodies and specifications to the proofs. They keep a theorem tied to the actual checked input rather than a separately transcribed circuit.

**Example:** changing a source gadget changes its parsed body, so a proof of equality to the old body must be checked again.

- [Bindings](Bindings.lean)
- [HoareBindings](HoareBindings.lean)
