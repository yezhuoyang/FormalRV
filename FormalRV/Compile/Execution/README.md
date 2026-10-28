# Source and target execution semantics and their matching

[Compiler proofs](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

This folder defines independent execution views of the parametric PPM source (`SourceExecution`)
and of the emitted QEC tree (`TargetExecution`), matches them action by action (`ExecutionMatch`,
`ExecutionSimulation`), and transports a matched execution between logical and encoded Hilbert
spaces (`EncodingSimulation`, `ExecutionEncoding`, `EncodedExecution`). Loops and calls expand only
in these proof views; the source and emitted programs keep their loops and gadget calls.
`CheckedExecution` is the proof-producing file entry point for quantum translation validation, and
`RankedExecution` adds the mandatory certificate for the declared code's rank and signs. The
modules build on `Code` and `Validation`; `Preparation`, `Source`, `Target`, `FileCertificate`,
`Register`, `Lowering`, `Injection` and `Passes` consume them.

| Folder | Subject | Main modules |
|---|---|---|
| [Dynamic/](Dynamic/) | Retained runtime guards: file-scope checks, preparation and record matching for every branch cursor, and executable source-aware replay with its quantum composition. | [DynamicReplayProducer](Dynamic/DynamicReplayProducer.lean), [DynamicReplaySimulation](Dynamic/DynamicReplaySimulation.lean), [DynamicPreparationMatch](Dynamic/DynamicPreparationMatch.lean), [DynamicFileScope](Dynamic/DynamicFileScope.lean) |
| [Guarded/](Guarded/) | Composition through retained QEC guards with branch-local cursor bookkeeping: a skipped body reserves its preparation bands while the active quantum and record observation is preserved. | [GuardedExecutionSimulation](Guarded/GuardedExecutionSimulation.lean), [GuardedTargetExecution](Guarded/GuardedTargetExecution.lean), [GuardedObservation](Guarded/GuardedObservation.lean), [GuardedCycle](Guarded/GuardedCycle.lean) |
| [Parametric/](Parametric/) | Structural loop laws for both interpreters and uniform composition of matched loop bodies over all trip counts, without enumerating parameter values. | [ParametricExpansion](Parametric/ParametricExpansion.lean), [ParametricReplay](Parametric/ParametricReplay.lean), [ParametricControlFlow](Parametric/ParametricControlFlow.lean) |
| [Preparation/](Preparation/) | Ideal preparation channels with dynamic source ancilla ports, execution matching with evolving ports, and the observation that traces out an old block left behind as physical garbage. | [PreparationExecution](Preparation/PreparationExecution.lean), [PreparationMatch](Preparation/PreparationMatch.lean), [PreparationObservation](Preparation/PreparationObservation.lean) |

Files here: [SourceExecution](SourceExecution.lean) (finite actions of the PPM source),
[TargetExecution](TargetExecution.lean) (independent view of the QEC tree),
[ExecutionMatch](ExecutionMatch.lean) (matching the two expansions),
[ExecutionSimulation](ExecutionSimulation.lean) (relational execution over both trees),
[ExecutionLaws](ExecutionLaws.lean) (quantum laws for the matcher),
[AddressedExecution](AddressedExecution.lean) (addressed signed-Pauli operator model),
[EncodingSimulation](EncodingSimulation.lean) (logical to encoded transport),
[ExecutionEncoding](ExecutionEncoding.lean) (exact encoding checks),
[EncodedExecution](EncodedExecution.lean) (public encoded-execution endpoint),
[ExecutionObservation](ExecutionObservation.lean) (observable consequences of the encoder),
[ObservedPreparationExecution](ObservedPreparationExecution.lean) (observation while old blocks remain),
[CanonicalInput](CanonicalInput.lean) (the declared source register as input contract),
[CanonicalSourceExecution](CanonicalSourceExecution.lean) (canonical source registers),
[CheckedExecution](CheckedExecution.lean) (proof-producing file entry point),
[RankedExecution](RankedExecution.lean) (mandatory code rank and signs),
[SurgeryEmission](SurgeryEmission.lean) (the eight-instruction R1 measurement template).

Check (these modules import every file here):
`lake build FormalRV.Compile.Execution.CanonicalSourceExecution FormalRV.Compile.Execution.Guarded.GuardedCycle FormalRV.Compile.Execution.Parametric.ParametricControlFlow FormalRV.Compile.Execution.SurgeryEmission`
