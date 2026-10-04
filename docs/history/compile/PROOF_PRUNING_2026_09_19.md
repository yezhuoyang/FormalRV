# Proof pruning â€” 2026-09-19

Deleted the superseded alternate retained-call compiler and its proof-only demonstrations.
Kept the native-output validator, all actual QPPM/QEC inputs, local protocol proofs, and
the remaining resource and compiler-bug regression tests. This is D5 cleanup, not closure
of D1â€“D4 or a change to the accepted resource theorem.

Dependency audit: every remaining Lean module and production script/compiler reference
was retained as a root, except blanket registrations in FormalRV.lean and ReviewQecExamples.ps1.
No retained Lean module imports a deleted module. Those two registration lists were updated.
The removed GeneratedCallDispatchControls tested the retired Lean dispatcher, not a native
OCaml output. Native call/guard controls and GeneratedCallLoopMutations remain.

Deleted: 71 Lean modules, 7,291 source lines (44 compiler modules and 27 proof demonstrations).
No source-code archive was created. Historical documentation may mention these retired APIs.

The retained `GeneratedCallLoopMutations` now reads the actual QEC loop directly. Its four
assertions are unchanged; it no longer imports an alternate compiler just to select that body.

## Validation

- All 71 source files are absent; no retained Lean imports or executable build registrations
  reference them. The library root dependency resolution and review-script syntax checks pass.
- The targeted Lean build completed successfully (4,140 jobs): `NativeScopedArtifact`,
  `ResourceComposition.Audit`, `ResourceComposition.Relocated`, `CallSummaries.Audit`,
  `EmittedExtraction.Nested`, and `GeneratedCallLoopMutations`. All four retained mutation-test
  theorems pass the clean-axiom gates. Log: `compiler/_scratch/proof-pruning-final-build.log`.
- Fresh OCaml export of `compiler/examples/checked_empty_guard.qppm` passes its Lean source,
  code, target, extraction, recursion, capacity, data and freshness gates. Logs:
  `compiler/_scratch/proof-pruning-export.log` and `proof-pruning-export-check.log`.
- Changed-file whitespace checks pass. This was a targeted verification, not a full corpus
  release. The initial broader build was superseded when the mutation-test dependency was cut;
  only the final successful build is counted as validation.

## Deleted modules

- `FormalRV.Compile.CallSyntaxTransport`
- `FormalRV.Compile.CanonicalRelocationFraming`
- `FormalRV.Compile.CommonCallBackend`
- `FormalRV.Compile.CommonCalleeSyntax`
- `FormalRV.Compile.CommonEmittedCompiler`
- `FormalRV.Compile.ComparedCallBackend`
- `FormalRV.Compile.ComparedCallTemplate`
- `FormalRV.Compile.ControlCallBackend`
- `FormalRV.Compile.ControlCallTemplate`
- `FormalRV.Compile.ControlNameSupply`
- `FormalRV.Compile.DeclaredCallBody`
- `FormalRV.Compile.DeclaredCallConstruction`
- `FormalRV.Compile.DeclaredCallLink`
- `FormalRV.Compile.DeclaredCounterExecution`
- `FormalRV.Compile.DeclaredCounterLowering`
- `FormalRV.Compile.DeclaredCounterReplay`
- `FormalRV.Compile.DeclaredCounterReturn`
- `FormalRV.Compile.DeclaredCounterSchedule`
- `FormalRV.Compile.DeclaredCounterSyntax`
- `FormalRV.Compile.DeclaredEmittedSyntax`
- `FormalRV.Compile.DeclaredReceiptIndex`
- `FormalRV.Compile.DeclaredRecordCompilerChoice`
- `FormalRV.Compile.DeclaredRecordCompilerHistory`
- `FormalRV.Compile.DeclaredRecordCompilerIteration`
- `FormalRV.Compile.DeclaredRecordCompilerLoop`
- `FormalRV.Compile.DeclaredRecordCompilerSequence`
- `FormalRV.Compile.DeclaredRecursiveRecordCompiler`
- `FormalRV.Compile.DeclaredStaticChoice`
- `FormalRV.Compile.HygienicTargetSyntax`
- `FormalRV.Compile.HygienicTargetTable`
- `FormalRV.Compile.HygienicTargetTransport`
- `FormalRV.Compile.LinkedFramedDecoding`
- `FormalRV.Compile.LinkedRecordCompilerSequence`
- `FormalRV.Compile.NestedCallFrame`
- `FormalRV.Compile.NestedControlCallTemplate`
- `FormalRV.Compile.OperandEnvironmentAgreement`
- `FormalRV.Compile.ProtocolEnvironmentAgreement`
- `FormalRV.Compile.RelativeTargetSyntax`
- `FormalRV.Compile.RelativeTargetTransport`
- `FormalRV.Compile.RelocatedCallEntry`
- `FormalRV.Compile.ScopedCallBackend`
- `FormalRV.Compile.ScopedCallTemplate`
- `FormalRV.Compile.SourceCounterCalls`
- `FormalRV.Compile.SymbolicCallReturn`
- `FormalRV.Examples.CompilerExport.GeneratedCallBackend`
- `FormalRV.Examples.CompilerExport.GeneratedCallDispatch`
- `FormalRV.Examples.CompilerExport.GeneratedCallDispatchControls`
- `FormalRV.Examples.CompilerExport.GeneratedCallDispatchReplay`
- `FormalRV.Examples.CompilerExport.GeneratedCallDispatchSurface`
- `FormalRV.Examples.CompilerExport.GeneratedCallLinkConstruction`
- `FormalRV.Examples.CompilerExport.GeneratedCallLoop`
- `FormalRV.Examples.CompilerExport.GeneratedCallLoopContext`
- `FormalRV.Examples.CompilerExport.GeneratedCallLoopReplay`
- `FormalRV.Examples.CompilerExport.GeneratedCallProducer`
- `FormalRV.Examples.CompilerExport.GeneratedCallSyntax`
- `FormalRV.Examples.CompilerExport.GeneratedCommonCallees`
- `FormalRV.Examples.CompilerExport.GeneratedComparedCall`
- `FormalRV.Examples.CompilerExport.GeneratedComparedDispatch`
- `FormalRV.Examples.CompilerExport.GeneratedControlCall`
- `FormalRV.Examples.CompilerExport.GeneratedControlNames`
- `FormalRV.Examples.CompilerExport.GeneratedDeclaredDescending`
- `FormalRV.Examples.CompilerExport.GeneratedDescendingCall`
- `FormalRV.Examples.CompilerExport.GeneratedEmittedSyntax`
- `FormalRV.Examples.CompilerExport.GeneratedFramedLoops`
- `FormalRV.Examples.CompilerExport.GeneratedLinkedDispatch`
- `FormalRV.Examples.CompilerExport.GeneratedNestedEnvironment`
- `FormalRV.Examples.CompilerExport.GeneratedPlacedCall`
- `FormalRV.Examples.CompilerExport.GeneratedStaticCall`
- `FormalRV.Examples.CompilerExport.GeneratedStaticReceipt`
- `FormalRV.Examples.CompilerExport.GeneratedTemplateCall`
- `FormalRV.Examples.CompilerExport.GeneratedTemplateDispatch`


## D5 endpoint reachability pass

The final endpoint plus every retained outside consumer reaches 295 of the 842 compiler
modules present at the start of this pass. An additional 18 compiler modules had no consumer
outside the blanket build registrations. Production references and useful standalone controls
were inspected before deletion; being outside the endpoint alone is not a deletion criterion.

Removed five unused wrappers, 417 lines in total:

- `DeclaredRecordCompilerControl`: alternate compiler receipt composition, with no retained caller.
- `ScopedCallResourceFrame`: unused semantic call-frame wrapper.
- `SymbolicPitch`: standalone symbolic allocation lemmas superseded at the endpoint by
  `NativeResourceRegions` and its checked resource bounds. `ResourcePitch` and `TableMax` remain.
- `SurgeryScope`: standalone resource demonstration superseded by native measurement reservations.
- `MeasurementManifest`: unused construction wrapper; the endpoint validates actual native plans
  through `NativePlanMeasurements` and `NativeLocalContracts`. The OCaml opaque manifest pass and
  `measurement_manifest` regression are retained.

Updated blanket registrations and current documentation. Historical checkpoint text explicitly
identifies the retired wrapper. Code semantics, preparation readout, system resource work and
standalone bug controls remain: no new deletion criterion is inferred for other tasks.

The runtime release report separately records validation; deletion alone does not close D5.
