# Verifier: inspect the assumptions behind a proof

The proof gate checks a declaration's transitive axioms. The Shor specification separately states the mathematical obligations an implementation must meet.

## A small example

A proof of $`P\Rightarrow Q`$ can be kernel-clean while leaving $`P`$ as a caller obligation. The gate checks proof dependencies; it does not establish that an assumption describes the selected paper or hardware.

The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. `sorryAx` and additional project axioms fail the gate. Inspect both the theorem statement and its gate result.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ProofGate.lean](ProofGate.lean)
- [ShorSpec.lean](ShorSpec.lean)
- [ProofSharing.lean](ProofSharing.lean)
