# FormalRV/PPM/Compiler — lowering the circuit IR into PPM programs, and certifying the backend trace

Compiles high-level circuits into the Pauli-product-measurement (PPM) layer and
certifies the lowering down to a backend SysCall trace. The pipeline is one
scripted flow, split across files: **classify** a circuit fragment → **lower**
the arithmetic `Gate` IR into a `PPMProgram` → **certify** the surgery-gadget /
QEC / backend-trace instance. A second, parametric track proves compile
correctness abstractly as *frame realization* (op = frame · U), independent of
any Shor content. This folder sits *below* the logical-circuit arithmetic layer
and *above* the QEC/backend SysCall layer; it does not model decoders or code
distance.

## Canonical entry points

- Concrete lowering + soundness — `FormalRV.Framework.CircuitToPPMInterface.compileArithmeticGateToPPM` (`Gate → PPMProgram`) with `…compileArithmeticGateToPPM_sound_from_primitives` (arithmetic-fragment soundness by induction, from four primitive obligations), in [CircuitFragmentClassifierAndCompiler.lean](CircuitFragmentClassifierAndCompiler.lean).
- Abstract compile-correctness — `FormalRV.PPM.Compiler.PPMCompilerCorrectness.compileToPPM_correct` (parametric frame-realization induction over `IsCliffordT`, base cases = the `PPMGadgetInterface` gadget obligations, `seq` case = the `realizes_comp` composition), in [PPMCompilerCorrectness.lean](PPMCompilerCorrectness.lean).
- Backend certification — `FormalRV.Framework.CircuitToPPMInterface.toySurgeryQECTraceLoweringEvidence : SurgeryQECTraceLoweringEvidence …` (structural match + schedule equation + trace match), in [BackendCertificationAndTraceLowering.lean](BackendCertificationAndTraceLowering.lean).

For proof status / honesty boundaries this folder does not carry its own gap-map;
the parent [../README.md](../README.md) owns the layer status (see its *Honesty
boundaries* and *Status* sections — e.g. the [[4,2,2]] surgery schedule and
backend-alignment caveats).

## Map

- [CircuitFragmentClassifierAndCompiler.lean](CircuitFragmentClassifierAndCompiler.lean) — `CircuitFragmentKind` + `classifyGateForPPMLowering` (arithmetic fragment is total; QPE-rotation / opaque rejected), the `Gate → PPMProgram` lowering, and its soundness reduction.
- [PPMCompilerCorrectness.lean](PPMCompilerCorrectness.lean) — `RealizesUpToFrame`, `realizes_comp` (Gottesman frame-update composition), `PPMGadgetInterface`, the worked T-gadget instance, and `success_transfer` (conditional).
- [SurgeryGadgetLoweringAndQECInstance.lean](SurgeryGadgetLoweringAndQECInstance.lean) — per-command counters + `ppmProgramResourceSummary`, surgery-gadget → QEC instance.
- [BackendCertificationAndTraceLowering.lean](BackendCertificationAndTraceLowering.lean) — surgery-trace projection + the toy trace-lowering evidence bundle.
- [ToffoliScheme.lean](ToffoliScheme.lean) / [ToffoliSchemeDischarge.lean](ToffoliSchemeDischarge.lean) — `ToffoliScheme` interface + `cczTeleportScheme` / `eightTScheme`, bridged to `Gate.applyNat (CCX)`.
- [StabProgram.lean](StabProgram.lean) — general Pauli-measurement program IR with outcome-conditional back-action over the Gottesman semantics.
- [CircuitToPPMInterface.lean](CircuitToPPMInterface.lean) / [CircuitToPPMInterfaceOverview.lean](CircuitToPPMInterfaceOverview.lean) / [CircuitToPPMInterfaceModuleEnd.lean](CircuitToPPMInterfaceModuleEnd.lean) — scope docs + import assembly (ModuleEnd is a 20-line stub).
- [EnrichedPPMStateAndIntegration.lean](EnrichedPPMStateAndIntegration.lean), [PPMBackendLoweringModel.lean](PPMBackendLoweringModel.lean), [PPMGadgetInstance.lean](PPMGadgetInstance.lean) — magic-aware state, backend model, gadget instances.

## Naming

Load-bearing vocabulary (PPM, frame, Real/Faithful/Measured/Weld) is in the
repo-root [../../../GLOSSARY.md](../../../docs/reference/GLOSSARY.md). Two namespaces coexist here:
the concrete lowering + backend files live in `FormalRV.Framework.CircuitToPPMInterface`;
the abstract correctness lives in `FormalRV.PPM.Compiler.PPMCompilerCorrectness`.
The one-level-up aggregator is [../Compiler.lean](../Compiler.lean).

## Related

- [../](..) — the parent PPM layer (IR, frame algebra, executor, resource counters).
- [../Semantics/](../Semantics) — the Gottesman / state-vector semantics this compiler targets.
- [../QECBridge/](../QECBridge/) — the PPM ↔ QEC interfaces the backend certification lowers into.
