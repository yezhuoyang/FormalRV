# Compile circuits into PPM operations

The remaining module defines measurement/correction programs and their stabilizer interpretation, including H and CNOT instances. Production compilation is documented in the main compiler guide.

## A small example

A teleportation gadget uses a prepared ancilla, measurements and outcome-conditioned corrections to implement the intended gate. The channel after discarding its private records must agree with that gate.

Use the current [.prog-to-system walkthrough](../../../compiler/README.md) for production commands; the reusable component tracks here have their own theorem scopes.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [StabProgram.lean](StabProgram.lean)
