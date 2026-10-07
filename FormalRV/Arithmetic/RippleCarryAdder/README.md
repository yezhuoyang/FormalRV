# Gidney ripple-carry addition

This folder contains the reversible patched adder: a forward cascade, sum-writing gates and a reverse cascade.

## A small example

The value contract is $`b\leftarrow(a+b)\bmod2^n`$, with a preserved and temporary carry wires cleaned. For n=3, 2+3 produces the bit pattern 101.

The reversible implementation differs from [MeasuredAdder](../MeasuredAdder/README.md), whose cleanup uses measurement and conditional phase correction.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [RippleCarryAdderDef.lean](RippleCarryAdderDef.lean)
- [RippleCarryAdderCorrectness.lean](RippleCarryAdderCorrectness.lean)
- [RippleCarryAdderResource.lean](RippleCarryAdderResource.lean)
- [RippleCarryAdderSpec.lean](RippleCarryAdderSpec.lean)
- [RippleCarryAdderPostStates.lean](RippleCarryAdderPostStates.lean)
- [RippleCarryAdderCostSkeleton.lean](RippleCarryAdderCostSkeleton.lean)
- [RippleCarryAdderForwardAndCost.lean](RippleCarryAdderForwardAndCost.lean)
- [RippleCarryAdderClassicalBridge.lean](RippleCarryAdderClassicalBridge.lean)
- [RippleCarryAdderDecideWitnesses.lean](RippleCarryAdderDecideWitnesses.lean)
- [RippleCarryAdderPropagationReverse.lean](RippleCarryAdderPropagationReverse.lean)

<details>
<summary>Additional modules in this directory</summary>

[RippleCarryAdderUncomputeCascade](RippleCarryAdderUncomputeCascade.lean).

</details>
