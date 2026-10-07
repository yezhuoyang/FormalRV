# Gidney-based modular addition

This standalone modular adder uses the patched reversible Gidney ripple-carry implementation.

## A small example

Add the constant, test reduction against N, conditionally restore, and erase the flag. The overall specification is $`|x,0\rangle\mapsto|(x+a)\bmod N,0\rangle`$ under the stated range conditions.

The repository's verified modular multiplier currently uses the Cuccaro path; do not infer integration from an equivalent standalone value theorem.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Def.lean](Def.lean)
- [Correctness.lean](Correctness.lean)
- [Resource.lean](Resource.lean)
- [PowerOfTwoCase.lean](PowerOfTwoCase.lean)
- [ForwardFaithfulness.lean](ForwardFaithfulness.lean)
- [ControlledPipeline.lean](ControlledPipeline.lean)
- [SwapSemantics.lean](SwapSemantics.lean)
- [CondAddTightFlag.lean](CondAddTightFlag.lean)
- [TimeCount.lean](TimeCount.lean)
