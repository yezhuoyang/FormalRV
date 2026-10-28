# Descent: circuit to Pauli-measurement compilation

This is the Lean side of `.prog → .qppm`: source transformations, the pass chain and the semantic relations used to validate output.

## A small example

If a pass proves $`\lbrack\!\lbrack C_1\rbrack\!\rbrack=\lbrack\!\lbrack C_0\rbrack\!\rbrack`$ and the next proves $`\lbrack\!\lbrack C_2\rbrack\!\rbrack=\lbrack\!\lbrack C_1\rbrack\!\rbrack`$, equality composes. Approximate passes instead carry explicit error bounds; those bounds must be transported and accumulated.

See the [compiler walkthrough](../../compiler/README.md). A theorem about the Lean pass requires the actual OCaml output to meet its validation and source-association conditions.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there. The pass chain's folders and files are described in
[Passes/README.md](Passes/README.md).

- [Passes/Ground/GroundSpec.lean](Passes/Ground/GroundSpec.lean)
- [Passes/Ground/GroundEndpoint.lean](Passes/Ground/GroundEndpoint.lean)
- [Passes/Ground/GroundSound.lean](Passes/Ground/GroundSound.lean)
- [Passes/Ground/GroundAdmit.lean](Passes/Ground/GroundAdmit.lean)
- [Passes/CliffordT/CliffordTEndpoint.lean](Passes/CliffordT/CliffordTEndpoint.lean)
- [Passes/Observable/ObsCapsule.lean](Passes/Observable/ObsCapsule.lean)
- [Passes/TraceNormSpec.lean](Passes/TraceNormSpec.lean)
- [CoherentPPM.lean](CoherentPPM.lean)
- [AngleDepth.lean](AngleDepth.lean)

<details>
<summary>Additional modules in this directory</summary>

[ApproxError](ApproxError.lean), [CallInv](CallInv.lean), [CtrlElim](CtrlElim.lean), [CtrlGadget](CtrlGadget.lean), [DictionaryLeg](DictionaryLeg.lean), [EmitterGadgetSoundness](EmitterGadgetSoundness.lean), [ExactQFTInPPM](ExactQFTInPPM.lean), [LadderProd](LadderProd.lean), [LowerRotN](LowerRotN.lean), [Parametric](Parametric.lean), [PPMCompile](PPMCompile.lean), [Prims](Prims.lean), [RealDictionary](RealDictionary.lean), [RotN](RotN.lean).

</details>
