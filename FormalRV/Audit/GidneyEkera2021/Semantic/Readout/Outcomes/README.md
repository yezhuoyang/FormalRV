# GidneyEkera2021: Readout/Outcomes

[Back to semantic index](../../README.md)

These proofs turn the final state assertion into a probability for the declared classical event. Recoverable outcomes, ideal Fourier outcomes and eventual factoring success are distinct statements.

**Example:** a lower bound `p` on a recoverable measurement event still needs the specified classical recovery step and all its hypotheses.

The outcome probabilities of the ideal inverse QFT (`ideal_iqft_selected_ge_eighth`, `ideal_iqft_recoverable_ge`),
the words of the readout event and the factoring and period clauses of the top `requires`, which read no program,
are in [SharedGadgets/Semantic/Readout/Outcomes](../../../../SharedGadgets/Semantic/Readout/Outcomes/README.md).

- [HoareReadoutDischarge](HoareReadoutDischarge.lean)
- [HoareReadoutEvent](HoareReadoutEvent.lean)
- [HoareRecoverEvent](HoareRecoverEvent.lean)
- [HoareSuccessRequires](HoareSuccessRequires.lean)
- [ReadBaseEvent](ReadBaseEvent.lean): GE2021's recoverable event over the records at `readBase`, the event Zhou2025's and Jacinto2026's top rows read (`eventProb_eq_band`)
- [Readout](Readout.lean)
- [ReadoutOutcomes](ReadoutOutcomes.lean)
- [SuccessEventBindings](SuccessEventBindings.lean): the parsed `bmodAbs` definition and top `outcomes` row are Ekerå's recoverable test
