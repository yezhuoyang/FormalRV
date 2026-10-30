# Shared gadgets: Resource/Logical/Gadgets/Loops

[Back to the shared gadgets' resource index](../../../README.md)

Closed-form counts of the multiplication and lookup loops.

- [MulFromLow](MulFromLow.lean): the Clifford counts of `mulAccLow` and `mulFromLowConst` (`mulAccLowCliffN`,
  `mulFromLowCliffN`) and the cost of `cosetPrepFromZero` (`cosetPrepLowCost`).
- [MulInPlaceCircuit](MulInPlaceCircuit.lean): the Clifford count of `mulAcc` (`mulAccCliffN`).
- [QromSegCoh](QromSegCoh.lean): the population weight `popW` and the leaf sum `qromLeafSum` of the unary QROM.
