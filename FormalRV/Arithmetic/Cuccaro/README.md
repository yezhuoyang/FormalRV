# Cuccaro ripple-carry addition

A forward MAJ chain computes carries; a reverse UMA chain deposits sum bits and restores the input/scratch structure.

The [complete adder walkthrough](../../Examples/Cuccaro/README.md) gives the actual
program and specification, a gate-by-gate example, the mathematical carry proof,
resource derivations and reproduction commands.

## A small example

For a=2 and b=3 on three value bits, the sum register becomes 5. Reversing the cleanup order matters: the carry information needed by each UMA must still be available.

Use the full adder contract, including placement and restored wires. A single MAJ identity is only the local induction step.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [CuccaroAdderDef.lean](CuccaroAdderDef.lean)
- [CuccaroAdderCorrectness.lean](CuccaroAdderCorrectness.lean)
- [CuccaroAdderResource.lean](CuccaroAdderResource.lean)
- [CuccaroFull.lean](CuccaroFull.lean)
- [CuccaroCorrectness.lean](CuccaroCorrectness.lean)
- [CuccaroDecoded.lean](CuccaroDecoded.lean)
- [Cuccaro.lean](Cuccaro.lean)
- [CuccaroAddConst.lean](CuccaroAddConst.lean)
- [CuccaroCompare.lean](CuccaroCompare.lean)
- [CuccaroModReduce.lean](CuccaroModReduce.lean)

<details>
<summary>Additional modules in this directory</summary>

[CuccaroSQIRCondAdd](CuccaroSQIRCondAdd.lean), [CuccaroSQIRDirtyFlag](CuccaroSQIRDirtyFlag.lean), [CuccaroSQIRModAdd](CuccaroSQIRModAdd.lean), [CuccaroSQIRStyle](CuccaroSQIRStyle.lean), [CuccaroSubConst](CuccaroSubConst.lean), [CuccaroVariantsResource](CuccaroVariantsResource.lean).

</details>
