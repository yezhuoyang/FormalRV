# Ekerå–Håstad probability analysis

These reusable probability lemmas group outcomes by integer labels. Linking them to a modular oracle is an additional semantic obligation.

## A small example

Labels a−bd that differ by a multiple of an order can describe the same group element. Equality of integer labels and equality of group elements therefore cannot be interchanged without a collision argument.

The probability formula is not automatically the Born distribution of every parsed approximate-arithmetic program. Keep that bridge explicit.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [EkeraHastad.lean](EkeraHastad.lean)
- [EkeraCombinatorics.lean](EkeraCombinatorics.lean)
- [EkeraEndToEnd.lean](EkeraEndToEnd.lean)
- [NonzeroSuccess.lean](NonzeroSuccess.lean)
- [Normalization.lean](Normalization.lean): the distribution sums to one (`sum_ehProb_eq_one`); the recoverable pairs have mass at least `1 − ehTail` (`recoverable_mass_ge`)
- [TailBound.lean](TailBound.lean)
- [Lattice2D.lean](Lattice2D.lean)
- [Recover.lean](Recover.lean)
- [RecoverEvent.lean](RecoverEvent.lean)
- [OffsetReduction.lean](OffsetReduction.lean)
- [ArithmeticBudget.lean](ArithmeticBudget.lean)

<details>
<summary>Additional modules in this directory</summary>

[FactoringReduction](FactoringReduction.lean), [ModularFourier](ModularFourier.lean), [ModularLabels](ModularLabels.lean), [SourceEvent](SourceEvent.lean).

</details>
