# Residue arithmetic for factoring

This folder develops the reusable classical and quantum ingredients of the residue-arithmetic approach used by the Gidney audit.

## A small example

A value can be represented by residues, e.g. x=8 gives (2,3) modulo (3,5). Recovering x uniquely needs a stated range smaller than the combined modulus; a tuple of residues alone does not specify that range.

Local CRT, arithmetic and amplitude lemmas are not a complete parsed Gidney2025 program proof. Follow the paper audit for the assembled status.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ArithPrelude.lean](ArithPrelude.lean)
- [CoherentControl.lean](CoherentControl.lean)
- [EkeraFibreEnergy.lean](EkeraFibreEnergy.lean)
- [EkeraLemma7.lean](EkeraLemma7.lean)
