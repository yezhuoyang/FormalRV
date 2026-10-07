# Core: gates, states and their meaning

The core defines circuit syntax and its Boolean, unitary and density-state interpretations. Higher layers reuse these meanings instead of assigning a new semantics to each paper.

## A small example

A controlled NOT sends $`|u,v\rangle`$ to $`|u,u\oplus v\rangle`$. On a density matrix its meaning is $`\rho\mapsto U\rho U^\dagger`$; with a spectator it is $`(U\otimes I)\rho(U\otimes I)^\dagger`$.

The matrix and density rules are the semantic foundation. Hardware latency, code distance and physical error rates belong to other layers.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Gate.lean](Gate.lean)
- [Boolean.lean](Boolean.lean)
- [QuantumGate.lean](QuantumGate.lean)
- [UnitarySem.lean](UnitarySem.lean)
- [PadAction.lean](PadAction.lean)
- [QuantumLib.lean](QuantumLib.lean)
- [UnitaryOps.lean](UnitaryOps.lean)
- [GateDecompositions.lean](GateDecompositions.lean)
- [NDSem.lean](NDSem.lean)
- [DensitySem.lean](DensitySem.lean)

<details>
<summary>Additional modules in this directory</summary>

[ApproxQFT](ApproxQFT.lean), [CliffordTRotations](CliffordTRotations.lean), [ControlCompile](ControlCompile.lean), [FoldMax](FoldMax.lean), [GateToUComDef](GateToUComDef.lean), [UComUnitary](UComUnitary.lean).

</details>
