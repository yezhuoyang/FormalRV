# CainXu2026: Readout/Outcomes

[Back to semantic index](../../README.md)

These proofs turn the final state assertion into a probability for the declared classical event. Recoverable outcomes, ideal Fourier outcomes and eventual factoring success are distinct statements.

**Example:** a lower bound `p` on a recoverable measurement event still needs the specified classical recovery step and all its hypotheses.

- [HoareReadoutEvent](HoareReadoutEvent.lean)
- [HoareSuccessBound](HoareSuccessBound.lean): from the parsed top `requires`, the Fourier
  reference reads a recoverable outcome with probability at least `1 − ehTail − 2^{−ehB}`
- [HoareSuccessConditions](HoareSuccessConditions.lean)
- [HoareSuccessTables](HoareSuccessTables.lean)
- [SuccessEventBindings](SuccessEventBindings.lean): the parsed `bmodAbs` definition and top `outcomes` row are Ekerå's recoverable test
