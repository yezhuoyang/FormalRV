# Compositional record-compiler receipts

[Lowering](../README.md) · [Conventions](../../../../docs/reference/CONVENTIONS.md)

This folder builds compositional compiler receipts on top of the [scoped lowering](../Scoped/README.md).
A receipt's executable tree and budget accompany erased proofs of replay, exact histories, resources and
decoding; it does not assume flat-record prefix growth, so it can be used recursively on both sides of a
retained loop. One recursive source walk constructs receipts for sequences and retained ascending and
descending loops at arbitrary depth, and guards, parameter choices and embeddings use the same receipt
interface. The call modules construct callee entry, callee-body receipts and the caller's returned state;
linking them to the published retained-call instruction is a separate obligation. No module of the default
target imports this folder; the [compiler-export fixtures](../../../Examples/CompilerExport/README.md)
consume it.

| Folder | Subject | Main modules |
|---|---|---|
| [Call/](Call/) | Callee entry from the caller's scope, cursor and resource frame, a complete callee-body receipt built with the common compiler, the caller-visible ports, record summaries and state it returns, and resumption of the caller after the return. | [CallEntryState](Call/CallEntryState.lean), [CallBodyConstruction](Call/CallBodyConstruction.lean), [CallBodyStateReturn](Call/CallBodyStateReturn.lean), [CallBodyContinuation](Call/CallBodyContinuation.lean) |
| [Context/](Context/) | The program compiler that accumulates recursive record histories in its state and consumes them when lowering conditional frames, including retained loops whose bodies use recursive record contexts and their return to the caller. | [RecordContextLowering](Context/RecordContextLowering.lean), [RecordContextLoopLowering](Context/RecordContextLoopLowering.lean), [RecordContextLoopReturn](Context/RecordContextLoopReturn.lean), [RecordContextProgram](Context/RecordContextProgram.lean) |
| [Counter/](Counter/) | Emitted descending counter loops: both body passes, two-binder admission, resource bounds checked in the decreasing source binder at ascending counter positions, the returned record summary and the caller return. | [RecordCompilerCounterLowering](Counter/RecordCompilerCounterLowering.lean), [CounterResourceSubstitution](Counter/CounterResourceSubstitution.lean), [RecordCompilerCounterReturn](Counter/RecordCompilerCounterReturn.lean) |
| [Descending/](Descending/) | A decreasing-binder body at increasing resource positions, its exact source replay in descending order, and decoding of the retained ascending counter structure. | [RecordCompilerDescending](Descending/RecordCompilerDescending.lean), [RecordCompilerDescendingExecution](Descending/RecordCompilerDescendingExecution.lean), [DescendingCounterSyntax](Descending/DescendingCounterSyntax.lean), [DescendingCounterReplay](Descending/DescendingCounterReplay.lean) |

Files here:

- Receipts: [RecordCompilerCertificate](RecordCompilerCertificate.lean) (the compositional receipt), [RecursiveRecordCompiler](RecursiveRecordCompiler.lean) (the recursive source walk), [RecordCompilerLoop](RecordCompilerLoop.lean) (retained loops), [RecordCompilerIteration](RecordCompilerIteration.lean) (loop reentry and iteration), [RecordCompilerSchedule](RecordCompilerSchedule.lean) (iteration along a binder schedule), [RecordCompilerPairSchedule](RecordCompilerPairSchedule.lean) (counter and iterator changing together), [RecordCompilerChoice](RecordCompilerChoice.lean) (parameter choices), [RecordCompilerControl](RecordCompilerControl.lean) (guards and embeddings), [RecordChoiceSyntax](RecordChoiceSyntax.lean) (decoding complementary choice loops).
- Calls: [SymbolicCallEntry](SymbolicCallEntry.lean) (symbolic resource bases), [SymbolicCallBody](SymbolicCallBody.lean) (one static callee result), [DeclaredCallSignature](DeclaredCallSignature.lean) (target declaration check), [DeclaredRecordCompilerCertificate](DeclaredRecordCompilerCertificate.lean) (declared data family), [LinkedRecordCompilerCertificate](LinkedRecordCompilerCertificate.lean) (receipts linked to a target gadget table), [LinkedCallRecordReturn](LinkedCallRecordReturn.lean) (caller record returns).
- Counters: [LoopPairContext](LoopPairContext.lean) (rebinding counter and iterator), [PlacedPairAdmission](PlacedPairAdmission.lean) (allocation readiness for two bindings), [ScopedCounterBudget](ScopedCounterBudget.lean) (bounds for counter positions), [SourceCounterReplay](SourceCounterReplay.lean) (unused target counter in source replay).

Check: `lake build FormalRV.Targets.Examples` builds every module here.
