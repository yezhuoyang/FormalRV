# What a Pauli measurement means

This folder supplies the semantic interpretation used to reason about measurement branches and corrections.

## A small example

For P=Z⊗Z, the even branch contains both |00⟩ and |11⟩. Acting on $`(|00\rangle+|11\rangle)/\sqrt2`$ leaves that coherence intact. Measuring each qubit separately would not.

Trace gives branch probability; branch summation gives the unconditioned channel. Resource counts do not establish either semantic property.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ProgramSemantics.lean](ProgramSemantics.lean)
- [PPMOperational.lean](PPMOperational.lean)
- [PPMSemanticsGeneral.lean](PPMSemanticsGeneral.lean)
- [PPMDenote.lean](PPMDenote.lean)
- [LogicalState.lean](LogicalState.lean)
