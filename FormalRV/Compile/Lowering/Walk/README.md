# Reference lowering walk with a threaded compiler context

[Lowering](../README.md) · [Conventions](../../../../docs/reference/CONVENTIONS.md)

This folder is the Lean reference of the R1 lowering walk. Its joint compiler-context invariant maintains
logical reservation, active prepared ports and newest source records together, and is extended with
retained record families and sparse reservations. Accepted lowering of local sequences, retained runtime
guards, hierarchical bodies and parameter choices constructs source correspondence, relative write
histories, resource windows and exact decoding of the emitted syntax; none of these is a theorem input.
The hierarchical and choice walks refuse calls and general loops instead of unrolling them. Source write
effects, inferred before lowering, justify keeping imported bindings at loop entry. The
[scoped lowering](../Scoped/README.md), [Calls](../Calls/) and [Loops](../Loops/) build on these modules;
`Compile/NativePlan` uses `ProductionPredicate`, `Compile/SyntaxComparison` uses `LocalLowering`, and the
[compiler-export fixtures](../../../Examples/CompilerExport/README.md) exercise them.

| Folder | Subject | Main modules |
|---|---|---|
| [Choice/](Choice/) | Both parameter arms compile against the same entry bindings and distinct resource bands; accepted lowering constructs the joined context, canonical sparse replay and exact decoding as two complementary retained loops. | [ChoiceLowering](Choice/ChoiceLowering.lean), [ChoiceContext](Choice/ChoiceContext.lean), [ChoiceSyntax](Choice/ChoiceSyntax.lean), [ChoiceSpine](Choice/ChoiceSpine.lean) |
| [Effect/](Effect/) | Source gadget write effects computed and checked before lowering, with recursive calls handled by a finite Boolean fixed-point search; the effects preserve imported loop bindings, prepared ports at recursive stubs and unwritten record namespaces. | [EffectInference](Effect/EffectInference.lean), [EffectLoopEntry](Effect/EffectLoopEntry.lean), [EffectRecordFamilies](Effect/EffectRecordFamilies.lean) |
| [Hierarchical/](Hierarchical/) | Recursive source-directed lowering through sequences and retained runtime guards, with source correspondence, export growth and allocation windows, exact syntax decoding, whole-file structure and quantum certificate coverage. | [HierarchicalLowering](Hierarchical/HierarchicalLowering.lean), [HierarchicalCorrect](Hierarchical/HierarchicalCorrect.lean), [HierarchicalSyntax](Hierarchical/HierarchicalSyntax.lean), [HierarchicalCoverage](Hierarchical/HierarchicalCoverage.lean) |
| [Local/](Local/) | Executable local R1 lowering with a threaded symbolic allocation and binding context: its joint invariant, source derivation, resource windows, decoding derivations and standalone QEC file. | [LocalLowering](Local/LocalLowering.lean), [LocalLoweringSound](Local/LocalLoweringSound.lean), [LocalLoweringTarget](Local/LocalLoweringTarget.lean), [LocalLoweringFile](Local/LocalLoweringFile.lean) |
| [Loop/](Loop/) | Imported bindings at loop boundaries: exports a preceding iteration may replace are invalidated, bindings free of the loop binder are transported between iterations, and the next slot supplies all four resource floors. | [LoopEntry](Loop/LoopEntry.lean), [LoopBinderContext](Loop/LoopBinderContext.lean), [LoopReentryContext](Loop/LoopReentryContext.lean) |
| [Recursive/](Recursive/) | Recursive parameter-choice arms compiled against the incoming bindings and successive allocation bands, with their histories, join invariants, sparse replay, export growth and declarations. | [RecursiveChoice](Recursive/RecursiveChoice.lean), [RecursiveChoiceCorrect](Recursive/RecursiveChoiceCorrect.lean), [RecursiveChoiceFile](Recursive/RecursiveChoiceFile.lean) |
| [Source/](Source/) | Source-directed write effects for every structural constructor, and agreement of source contexts and source expansion when administrative target binders or loop counters change. | [SourceEffects](Source/SourceEffects.lean), [SourceContextTransport](Source/SourceContextTransport.lean), [SourceExpansionTransport](Source/SourceExpansionTransport.lean), [SourceCounterExpansion](Source/SourceCounterExpansion.lean) |

Files here:

- Contexts: [CompilerContext](CompilerContext.lean) (joint context invariant), [FamilyCompilerContext](FamilyCompilerContext.lean) (with retained record families), [FamilySparseContext](FamilySparseContext.lean) (with sparse reservations), [ContextHistory](ContextHistory.lean) (differences between contexts), [EmbeddedContext](EmbeddedContext.lean) (embedding entry and exit), [EnvironmentTransport](EnvironmentTransport.lean) (administrative scalar bindings).
- Lowering steps: [FactorCompilation](FactorCompilation.lean) (factor grounding), [SurgeryComposition](SurgeryComposition.lean) (local measurement matching), [ZeroFrame](ZeroFrame.lean) (zero resource offsets), [PortPreparation](PortPreparation.lean) (preparation exports), [GuardLowering](GuardLowering.lean) (retained runtime guard), [GuardExports](GuardExports.lean) (guard export weakening), [RecordFamilyGuards](RecordFamilyGuards.lean) (guard return for record families), [RecordFamilyBinderContext](RecordFamilyBinderContext.lean) (record families across rebinding).
- Predicates: [PredicateLowering](PredicateLowering.lean) (parameter-predicate translator), [ProductionPredicate](ProductionPredicate.lean) (Lean model of the `gexpr.ml` predicate shapes).
- Histories: [LoweringHistory](LoweringHistory.lean) (relative write histories), [SparseLoweringHistory](SparseLoweringHistory.lean) (histories under sparse replay), [SparseSourceEffects](SparseSourceEffects.lean) (effects under sparse replay).

Check: `lake build FormalRV.Targets.Examples` builds every module here; the default target `FormalRV` imports
only part of this folder.
