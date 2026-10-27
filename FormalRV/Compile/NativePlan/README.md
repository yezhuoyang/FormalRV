# Native lowering plans: admission of the OCaml lowering walk's output

[Compiler proofs](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

This folder checks the plan exported by the actual OCaml lowering walk against its source and its
emitted `.qec` text. `NativeLoweringPlan` holds the exported data: private record and port
metadata, entry and exit snapshots, loop pitches and the selected finite call summaries.
`NativePlanArtifact` associates a finite plan certificate with the independently parsed source and
checks every significant QEC line against the total renderer; the `NativePlan*` gates then check
coverage, headers, operands, records, measurements, calls, recursion, reservations, port bounds and
allocation windows, and each gate's docstring names the obligations it leaves to another gate. `NativeFamilyArtifact` is the public family endpoint, in which artifact
admission (D1, D2) and allocation (D3) use identical objects. The modules build on `Lowering`,
`Admission`, `Target` and `SyntaxComparison`; the fixtures in `Examples/CompilerExport`,
`Examples/ResourceComposition`, `Examples/LocalProtocols`, `Examples/GlobalCapacity` and
`Examples/EmittedExtraction` consume them.

| Folder | Subject | Main modules |
|---|---|---|
| [Resource/](Resource/) | Resource certificates built from native admission: decoding and allocation evidence constructed by walking the native sequence tree, regions, loops, relocated instructions and finite call graphs; `NativeResourceAudit` expands calls and loops at an explicit parameter environment and accepts per environment. | [NativeResourceAudit](Resource/NativeResourceAudit.lean), [NativeResourceConstruction](Resource/NativeResourceConstruction.lean), [NativeResourceGraph](Resource/NativeResourceGraph.lean), [NativeResourceRegions](Resource/NativeResourceRegions.lean) |

Files here: [NativeLoweringPlan](NativeLoweringPlan.lean) (the exported plan data),
[NativePlanArtifact](NativePlanArtifact.lean) (plan tied to source and emitted text),
[NativeScopedArtifact](NativeScopedArtifact.lean) (source-scope pass before the native passes),
[NativeFamilyArtifact](NativeFamilyArtifact.lean) (public family endpoint),
[NativeLocalContracts](NativeLocalContracts.lean) (D2 local protocol evidence),
[NativePlanCoverage](NativePlanCoverage.lean) (structural admission of children, seams, controls and calls),
[NativePlanHeaders](NativePlanHeaders.lean) (header capacities),
[NativePlanOperands](NativePlanOperands.lean) (source-linked operands and prepared ports),
[NativePlanPortBounds](NativePlanPortBounds.lean) (prepared-port bounds),
[NativePlanRecords](NativePlanRecords.lean) (record producers and adaptive selectors),
[NativePlanMeasurements](NativePlanMeasurements.lean) (measurement leaves),
[NativePlanCalls](NativePlanCalls.lean) (the call arm),
[NativePlanRecursion](NativePlanRecursion.lean) (recurrences tied to source bodies),
[NativePlanReservations](NativePlanReservations.lean) (loop allocator against the emitted body),
[NativePlanAllocation](NativePlanAllocation.lean) (allocation intervals),
[NativePlanWindows](NativePlanWindows.lean) (allocation windows from leaf admission),
[NativePlanLoopWindows](NativePlanLoopWindows.lean) (pitches composed with the four windows),
[NativeParentCount](NativeParentCount.lean) (distinct-parent arithmetic),
[EmittedExtraction](EmittedExtraction.lean) (parent extraction after loop relocation),
[QecCallRecords](QecCallRecords.lean) (a call's authored-record window),
[QecPhysicalCapacity](QecPhysicalCapacity.lean) (physical storage for admitted reservations).

Check (these modules import every file here):
`lake build FormalRV.Compile.NativePlan.NativeFamilyArtifact FormalRV.Compile.NativePlan.QecCallRecords FormalRV.Compile.NativePlan.Resource.NativeResourceConstruction`
