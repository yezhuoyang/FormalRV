# QParamPPM: the logical measurement language

A `.qppm` program records Pauli-product measurements, rotations, prepared ports, corrections, calls and loops. Physical code and decoder choices enter later.

## A small example

`measure Z data[a] Z data[b] -> c[0]` records the parity of two logical Z observables. It preserves coherence within each parity subspace; it is not equivalent to separately measuring both logical bits.

Read [PPM semantics](../PPM/Semantics/README.md), [specifications](../QParamSpecPPM/README.md) and the [compiler examples](../../compiler/examples/README.md).

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Ast.lean](Ast.lean)
- [File.lean](File.lean)
- [Parser.lean](Parser.lean)
- [Render.lean](Render.lean)
- [CanonExprs.lean](CanonExprs.lean)
- [CallArgs.lean](CallArgs.lean)
- [Denote.lean](Denote.lean)
- [Instrument.lean](Instrument.lean)
- [ToCirc.lean](ToCirc.lean)
- [ScopedCalls.lean](ScopedCalls.lean)

<details>
<summary>Additional modules in this directory</summary>

[ClosedBranchScoping](ClosedBranchScoping.lean), [DictBridge](DictBridge.lean), [GenericQuarterBranch](GenericQuarterBranch.lean), [GenericQuarterChannel](GenericQuarterChannel.lean), [GenericQuarterPhysical](GenericQuarterPhysical.lean), [GenericQuarterProduction](GenericQuarterProduction.lean), [GenericTChannel](GenericTChannel.lean), [GenericTNegative](GenericTNegative.lean), [GenericTPhysical](GenericTPhysical.lean), [GenericTProduction](GenericTProduction.lean), [HLoopEncapsulation](HLoopEncapsulation.lean), [JunkForget](JunkForget.lean), [LadderConjugation](LadderConjugation.lean), [MeasureResetCore](MeasureResetCore.lean), [PauliAlgebra](PauliAlgebra.lean), [PauliBasisConjugation](PauliBasisConjugation.lean), [PauliBasisPin](PauliBasisPin.lean), [PauliLadderChannel](PauliLadderChannel.lean), [PauliLadderConjugation](PauliLadderConjugation.lean), [PauliLadderPin](PauliLadderPin.lean), [PauliMeasurementChannel](PauliMeasurementChannel.lean), [PauliMeasurementSupport](PauliMeasurementSupport.lean), [PauliProductResources](PauliProductResources.lean), [PendingDerivation](PendingDerivation.lean), [QuarterRotAlgebra](QuarterRotAlgebra.lean), [QuarterRotChannel](QuarterRotChannel.lean), [QuarterRotEncapsulation](QuarterRotEncapsulation.lean), [QuarterRotGeneral](QuarterRotGeneral.lean), [QuarterRotPin](QuarterRotPin.lean), [RecordedBranchJunk](RecordedBranchJunk.lean), [RotMerge](RotMerge.lean), [RotMergeSoundness](RotMergeSoundness.lean), [Substitution](Substitution.lean), [Synthesis](Synthesis.lean), [TActualPrefix](TActualPrefix.lean), [TCompiledComposition](TCompiledComposition.lean), [TInjectionAlgebra](TInjectionAlgebra.lean), [TInjectionPin](TInjectionPin.lean), [TPreparation](TPreparation.lean), [TProjectionBridge](TProjectionBridge.lean), [TRecordAllocation](TRecordAllocation.lean), [TResourceComposition](TResourceComposition.lean).

</details>
