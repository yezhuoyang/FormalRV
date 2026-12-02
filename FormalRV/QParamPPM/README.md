# QParamPPM: the `.qppm` logical measurement language

[FormalRV](../../README.md) · [Previous layer: QParam](../QParam/README.md) · [Specifications: QParamSpecPPM](../QParamSpecPPM/README.md) · [Next layer: QParamQEC](../QParamQEC/README.md) · [PPM foundations](../PPM/README.md)

A `.qppm` program records Pauli-product measurements, Pauli frame updates, rotations, magic-state
preparations, record-conditioned blocks, calls and loops, with the parameters and loop structure of the
`.prog` it was compiled from; codes and decoders enter one layer down, in `.qec`. This folder defines
the language: its syntax `QParamPPMAST` ([Ast](Ast.lean)), the reader and printer ([File](File.lean),
[Parser](Parser.lean), [Render](Render.lean)), a bit-value denotation and its agreement with
`Circ.denote` ([Denote](Denote.lean)), a branch-sensitive semantics ([Instrument](Instrument.lean)) and
the leaves as `Circ` circuits ([ToCirc](ToCirc.lean)), through which a program reaches `BaseCom` by the
one lowering `Circ.toBaseCom`. The subfolders prove that the emitted gadgets (Pauli measurements,
quarter rotations, `T` injection, the `|CCZ⟩` templates) are the channels they stand for. The
`.prog` → `.qppm` passes ([Descent](../Descent/README.md)), the `.qppm` specifications
([QParamSpecPPM](../QParamSpecPPM/README.md)) and the `.qppm` → `.qec` proofs ([Compile](../Compile/README.md))
consume it.

## Example

The Primer's `mz` gadget, from [primer.qppm/mz.qppm](../Examples/Primer/primer.qppm/mz.qppm):

```
gadget mz(q0, cb):
  measure Z q[q0] -> c[cb]
  when c[cb]:
    frame X q[q0]
```

`parseFile` reads the body as `.app (.measP [⟨q0, .z, .q⟩] ⟨cb, .c⟩) (.cond ⟨cb, .c⟩ (.frameP [⟨q0, .x, .q⟩]))`
(`target_body_pin` in [MzCompilerCertificate](../Examples/Primer/MzCompilerCertificate.lean)).
`ToCirc` lowers the measurement to a `CNOT` from `q0` to a measurement ancilla `a`, a measurement of `a`
into the record, and the `CNOT` again; the frame becomes a record-conditioned `X`. `mz_lands_in_zero`
([MeasureResetCore](MeasureResetCore.lean)) proves that on any input clean at `a` and at the record, the
result is supported on $`|0\rangle`$ at `q0`. A product such as `measure Z q[a] Z q[b] -> c[0]`
([Examples/QParamPPM/ZZmerge.qppm](../Examples/QParamPPM/ZZmerge.qppm/main.qppm)) records the parity of
two wires; it keeps coherence within each parity subspace, unlike measuring both wires.

## Layout

| Path | What it holds |
|---|---|
| [CczTeleport/](CczTeleport/README.md) | The `\|CCZ⟩` template (S-CCZ), its Toffoli form (S-CCX, [Ccx/](CczTeleport/Ccx/)), the `\|AutoCCZ⟩` template (S-ACCX, [Auto/](CczTeleport/Auto/)) and the AND cell (S-AND, [And/](CczTeleport/And/)) as channels on the data plus junk that data observables cannot see ([Capsule](CczTeleport/Capsule.lean), [Ideal](CczTeleport/Ideal.lean), [Invis](CczTeleport/Invis.lean)). |
| [Pauli/](Pauli/) | The emitted Pauli-product measurement: commutation of symbolic products, local basis changes, parity ladders of any length, the recorded measurement channel and its resource support ([PauliAlgebra](Pauli/PauliAlgebra.lean), [PauliLadderChannel](Pauli/PauliLadderChannel.lean), [PauliMeasurementChannel](Pauli/PauliMeasurementChannel.lean)). |
| [Quarter/](Quarter/) | The π/4 gadget: the XOR-parity correction, the four-branch gadget against a `\|Y+⟩` ancilla at every axis, and the generic quarter channel with its resource junk ([QuarterRotGeneral](Quarter/QuarterRotGeneral.lean), [GenericQuarterChannel](Quarter/GenericQuarterChannel.lean)). |
| [T/](T/) | `T` injection on any Pauli axis: preparation, the emitted prefix, the branch algebra, the recorded channel collapsing to one π/8 rotation, record allocation and resource composition ([TPreparation](T/TPreparation.lean), [GenericTChannel](T/GenericTChannel.lean), [TResourceComposition](T/TResourceComposition.lean)). |
| [Ast.lean](Ast.lean), [File.lean](File.lean), [Parser.lean](Parser.lean), [Render.lean](Render.lean) | `QParamPPMAST` and `QppmFile`; the file reader `parseFile`; the statement leaves; the printer `renderFile`. |
| [Denote.lean](Denote.lean), [Instrument.lean](Instrument.lean), [ToCirc.lean](ToCirc.lean) | The bit-value semantics with `toQParamPPMAST_denote` and `mergeCliffords_denote`; the branch-sensitive `eval` over leaf and call algebras; the leaves as `Circ`, the allocator `allocCircAt` and `toCircFresh`. |
| [ScopedCalls.lean](ScopedCalls.lean), [Synthesis.lean](Synthesis.lean), [CallArgs.lean](CallArgs.lean), [CanonExprs.lean](CanonExprs.lean) | Private resource scopes for gadget calls; a realization for an opaque synthesis request; the calls of a program with their arguments; expressions re-spelled in the verified normal form. |
| [DictBridge.lean](DictBridge.lean), [RotMerge.lean](RotMerge.lean), [RotMergeSoundness.lean](RotMergeSoundness.lean), [PendingDerivation.lean](PendingDerivation.lean) | The symbolic gate dictionary is the verified one; the deferred Clifford frame as one local rewrite and the merger's correctness; derivations of the pending-run compiler. |
| [LadderConjugation.lean](LadderConjugation.lean), [MeasureResetCore.lean](MeasureResetCore.lean), [HLoopEncapsulation.lean](HLoopEncapsulation.lean), [JunkForget.lean](JunkForget.lean), [RecordedBranchJunk.lean](RecordedBranchJunk.lean) | Gadget channels: the `CX` ladder turns the parity projector into the Pauli-product projector; `mz`; an `H` loop encapsulates `n` Hadamards and its junk is invisible to `forgetRest`; resource junk of the four recorded branches. |
| [SEMANTICS_ALLOWLIST.txt](SEMANTICS_ALLOWLIST.txt) | The declarations allowed to take a `.qppm` program to a semantic object, checked by `scripts/checks/check_semantics_rails.py`. |

## Entry points

- `QParamPPMAST`, `QppmFile` ([Ast.lean](Ast.lean)); `parseFile` ([File.lean](File.lean)); `renderFile` ([Render.lean](Render.lean)).
- `toQParamPPMAST_denote` ([Denote.lean](Denote.lean)): the arrow `Circ.toQParamPPMAST` preserves `Circ.denote` on `Circ.basisSafe` programs.
- `toCircFresh`, `allocCircAt` ([ToCirc.lean](ToCirc.lean)), used by `ppmDenote` in [QParamSpecPPM](../QParamSpecPPM/README.md).
- `ccz_channel`, `invis_cczJunk` ([CczTeleport/](CczTeleport/README.md)); `mz_lands_in_zero` ([MeasureResetCore.lean](MeasureResetCore.lean)).

## Check

- Every module here except `CallArgs` is in the default target `lake build FormalRV`; `CallArgs` is built by `lake build FormalRV.Targets.All`.
- `lake build FormalRV.QParamPPM.MeasureResetCore` checks the example's channel fact; `lake build FormalRV.Examples.Primer.MzPPMSpecSat` uses it on the parsed artifact.
