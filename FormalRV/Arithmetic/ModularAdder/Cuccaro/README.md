# Cuccaro-based modular addition

This is the modular add-constant implementation used by the SQIR-style multiplier in this repository.

## A small example

Assuming $`0\le x,a<N`$, the target is $`(x+a)\bmod N`$. For x=5,a=3,N=7 it is 1; for x=1 with the same parameters it is 4. Both branches must clean the comparison flag.

The register layout and arithmetic preconditions are part of the theorem, not optional conventions.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Correctness](../../Cuccaro/CuccaroSQIRDirtyFlag/CuccaroControlledModularAddCorrectness.lean) (`sqir_style_controlledModAddConst_gate_clean`; the uncontrolled `sqir_style_modAddConst_clean_gate_clean` is in [CleanIdentityAndTotalTheorem.lean](../../Cuccaro/CuccaroSQIRDirtyFlag/CuccaroCleanModularAddCorrectness/CleanIdentityAndTotalTheorem.lean))
- [Resource.lean](Resource.lean)
- [T-counts](../../Cuccaro/CuccaroVariantsResource.lean) (`tcount_sqir_style_modAddConst_clean_gate`, `tcount_sqir_style_controlledModAddConst_gate`)
