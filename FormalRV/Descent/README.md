# Descent: from `.prog` to `.qppm` in Lean

[FormalRV](../../README.md) · [Source: QParam](../QParam/README.md) · [Target: QParamPPM](../QParamPPM/README.md) · [Pass chain](Passes/README.md) · [Pass design](../../docs/design/PROG_TO_QPPM_PASSES.md) · [OCaml compiler](../../compiler/README.md)

This folder is the Lean side of the `.prog` → `.qppm` compiler. [Passes/](Passes/README.md) states the
passes of the OCaml front end (`compiler/lib/prog_to_qppm`) as inference rules and functions and proves
them sound: P2b control elimination, the P3 gate dictionary, the P4 Clifford merge, P5 template
selection, P6 allocation and the P8 transport of spec rows. Its endpoint `ground_endpoint` says that
the printed artifact denotes a channel that lowers the source's channel up to junk on fresh
resources, within the synthesis budget of the instantiated program, and `endpoint_spec` carries a
parsed source spec to the artifact. The files at this folder's root are the source passes (call
inlining, control elimination; `Passes/P2b` builds on [CtrlGadget](CtrlGadget.lean)) and the older
direct compilers from `Circ` to rotations and PPM (`Circ.toPPM?`, `Circ.toPPMSym`,
`Circ.toQParamPPMAST`); the pass chain's P3 rules reuse the symbolic gate recipes of
[CoherentPPM/Compiler.lean](CoherentPPM/Compiler.lean), and the examples' artifact equations are
stated over `Circ.toQParamPPMAST`. The paper audits' `Semantic/Compilation` folders and the examples
consume both. New pass proofs go in `Passes/`.

## Example

The Primer's `mz` gadget before and after compilation, from
[primer.prog/mz.prog](../Examples/Primer/primer.prog/mz.prog) and
[primer.qppm/mz.qppm](../Examples/Primer/primer.qppm/mz.qppm):

```
gadget mz[q: q0 + 1, c: cb + 1](q0, cb):
  measure q0 ↦ c[cb]
  when c[cb]:
    X(q0)
```

```
gadget mz(q0, cb):
  measure Z q[q0] -> c[cb]
  when c[cb]:
    frame X q[q0]
```

The measurement becomes a single-wire `Z` measurement and the conditional `X` becomes a Pauli frame
update, which costs no physical operation. `MzCompilerCertificate.artifact_is_compilation`
([Examples/Primer/MzCompilerCertificate.lean](../Examples/Primer/MzCompilerCertificate.lean)) proves by
`decide` that the compiler produces exactly the parsed artifact body,
`(compilePPM sourceBody).map railNorm = some targetBody`, where `compilePPM` is `Circ.toQParamPPMAST`.
Exact passes compose by equality of channels; approximate passes (P5 synthesis) carry an error bound
that the chain adds up into the row's `within` term.

## Layout

| Path | What it holds |
|---|---|
| [Passes/](Passes/README.md) | The verified pass chain, described in its own README: [Admit/](Passes/Admit/), [Budget/](Passes/Budget/), [CczLeaf/](Passes/CczLeaf/), [CliffordT/](Passes/CliffordT/), [Ground/](Passes/Ground/), [MapInline/](Passes/MapInline/), [Noise/](Passes/Noise/), [Observable/](Passes/Observable/), [P2b/](Passes/P2b/), [P2bContract/](Passes/P2bContract/), and the front-end, spec-row and synthesis files. |
| [CoherentPPM.lean](CoherentPPM.lean), [CoherentPPM/](CoherentPPM/) | The coherent compiler `Circ.toQParamPPMAST` and its resource count ([Compiler](CoherentPPM/Compiler.lean)), its event list, allocator and census ([Events](CoherentPPM/Events.lean)), and `#guard` checks ([Validation](CoherentPPM/Validation.lean)). |
| [PPMCompile.lean](PPMCompile.lean), [Parametric.lean](Parametric.lean) | `Circ.rots?` and `Circ.toPPM?` by one rule per constructor, with `toPPM?_denote`; the parametric compiler `Circ.toPPMSym`, which keeps parameters and loops. |
| [CallInv.lean](CallInv.lean) with [its fuel lemmas](CallInv/Fuel.lean), [CtrlElim.lean](CtrlElim.lean) with [one layer](CtrlElim/OneLayer.lean), [CtrlGadget.lean](CtrlGadget.lean), [Prims.lean](Prims.lean) | Source passes: call inlining and `inv` by rotation reversal; control elimination through one reused ancilla; control over a gadget call through a controlled twin (ported to OCaml as `compiler/lib/prog_to_qppm/ctrl_elim.ml`); bodies for the `prim` stages of `shorProgram`. |
| [AngleDepth.lean](AngleDepth.lean), [RotN.lean](RotN.lean), [LowerRotN.lean](LowerRotN.lean), [EmitterGadgetSoundness.lean](EmitterGadgetSoundness.lean) | Rotations `RotN` at angle `π/2^e`, their matrices, their exact PPM lowering `lowerRotN` by a cascade of teleport blocks, and the emitter's rotation gadgets against it. |
| [ExactQFTInPPM.lean](ExactQFTInPPM.lean), [ApproxError.lean](ApproxError.lean), [LadderProd.lean](LadderProd.lean), [DictionaryLeg.lean](DictionaryLeg.lean), [RealDictionary.lean](RealDictionary.lean) | The inverse QFT in the rotation IR: the exact rotation list (`exactIQFT_denote`), the error of dropping small rotations (`prod_dist_le`), and the bit-reversal dictionary to `uc_eval` and to the QFT definitions. |
| [COMPILATION_RULES.md](COMPILATION_RULES.md), [METHOD.md](METHOD.md), [SHOR_PPM_PROGRAM.md](SHOR_PPM_PROGRAM.md) | Notes on the root-level compiler: its rules for vanilla Shor, how it was verified, and the parametric form of the modular multiplier that it produces. |

## Entry points

- `ground_endpoint` ([Passes/Ground/GroundEndpoint.lean](Passes/Ground/GroundEndpoint.lean)) and `endpoint_spec` ([Passes/Ground/GroundSpec.lean](Passes/Ground/GroundSpec.lean)).
- `ctrlElim_sound` ([Passes/P2bContract/ProgramMain.lean](Passes/P2bContract/ProgramMain.lean)), P2b as an exact channel equality on inputs clean on the added wires.
- `OCapsule` ([Passes/Observable/ObsCapsule.lean](Passes/Observable/ObsCapsule.lean)), the region contract; `TraceNormRow` ([Passes/TraceNormSpec.lean](Passes/TraceNormSpec.lean)), the meaning of `within ||Tr_anc(.)||_1 <= E`; `transportRow` ([Passes/SpecText.lean](Passes/SpecText.lean)), P8.
- `Circ.toQParamPPMAST` ([CoherentPPM/Compiler.lean](CoherentPPM/Compiler.lean)); `toPPM?_denote` ([PPMCompile.lean](PPMCompile.lean)).

## Check

- `lake build FormalRV.Descent.Passes.Ground.GroundSpec` builds the endpoint and its specification form.
- `lake build FormalRV.Examples.Primer.MzCompilerCertificate` checks the example above.
- The default target `lake build FormalRV` builds every module here except some files of `Passes/` (in `Admit/`, `Budget/`, `MapInline/`, `Ground/` and a few others) that only examples and audits import; `lake build FormalRV.Targets.All` builds those.
