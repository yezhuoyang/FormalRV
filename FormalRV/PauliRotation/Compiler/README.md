# Compile and schedule Pauli rotations

This layer turns Pauli-rotation programs into lower representations and checks selected optimization/scheduling relations.

## A small example

Commuting rotations may be swapped without changing their unitary. A capacity-K logical layer can contain at most K admitted operations, but machine runtime also depends on the operations\' physical implementations.

Keep the exact/approximate semantic contract separate from hardware reservations. Production pipeline commands are in the [compiler guide](../../../compiler/README.md).

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ToPPM/Induction.lean](ToPPM/Induction.lean)
- [ToPPM/GadgetLowering.lean](ToPPM/GadgetLowering.lean)
- [ToPPM/Lowering.lean](ToPPM/Lowering.lean)
- [GateDictionary.lean](GateDictionary.lean)
- [GateBridge.lean](GateBridge.lean)
- [Scheduler.lean](Scheduler.lean)
- [QFTLadder.lean](QFTLadder.lean)
- [ToPPM/TBlock.lean](ToPPM/TBlock.lean)
- [ToPPM/TBlockNeg.lean](ToPPM/TBlockNeg.lean)
- [ToPPM/SBlock.lean](ToPPM/SBlock.lean)
