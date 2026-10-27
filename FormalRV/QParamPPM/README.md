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

[DictBridge](DictBridge.lean), [GenericQuarterBranch](Quarter/GenericQuarterBranch.lean), [GenericQuarterChannel](Quarter/GenericQuarterChannel.lean), [GenericQuarterPhysical](Quarter/GenericQuarterPhysical.lean), [GenericQuarterProduction](Quarter/GenericQuarterProduction.lean), [GenericTChannel](T/GenericTChannel.lean), [GenericTNegative](T/GenericTNegative.lean), [GenericTPhysical](T/GenericTPhysical.lean), [GenericTProduction](T/GenericTProduction.lean), [HLoopEncapsulation](HLoopEncapsulation.lean), [JunkForget](JunkForget.lean), [LadderConjugation](LadderConjugation.lean), [MeasureResetCore](MeasureResetCore.lean), [PauliAlgebra](Pauli/PauliAlgebra.lean), [PauliBasisConjugation](Pauli/PauliBasisConjugation.lean), [PauliBasisPin](Pauli/PauliBasisPin.lean), [PauliLadderChannel](Pauli/PauliLadderChannel.lean), [PauliLadderConjugation](Pauli/PauliLadderConjugation.lean), [PauliLadderPin](Pauli/PauliLadderPin.lean), [PauliMeasurementChannel](Pauli/PauliMeasurementChannel.lean), [PauliMeasurementSupport](Pauli/PauliMeasurementSupport.lean), [PauliProductResources](Pauli/PauliProductResources.lean), [PendingDerivation](PendingDerivation.lean), [QuarterRotAlgebra](Quarter/QuarterRotAlgebra.lean), [QuarterRotChannel](Quarter/QuarterRotChannel.lean), [QuarterRotEncapsulation](Quarter/QuarterRotEncapsulation.lean), [QuarterRotGeneral](Quarter/QuarterRotGeneral.lean), [QuarterRotPin](Quarter/QuarterRotPin.lean), [RecordedBranchJunk](RecordedBranchJunk.lean), [RotMerge](RotMerge.lean), [RotMergeSoundness](RotMergeSoundness.lean), [Synthesis](Synthesis.lean), [TActualPrefix](T/TActualPrefix.lean), [TCompiledComposition](T/TCompiledComposition.lean), [TInjectionAlgebra](T/TInjectionAlgebra.lean), [TInjectionPin](T/TInjectionPin.lean), [TPreparation](T/TPreparation.lean), [TProjectionBridge](T/TProjectionBridge.lean), [TRecordAllocation](T/TRecordAllocation.lean), [TResourceComposition](T/TResourceComposition.lean).

</details>
