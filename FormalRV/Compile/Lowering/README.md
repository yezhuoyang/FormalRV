# Lowering proofs for the R1 walk

[Compiler proofs](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

This folder holds the Lean reference of the R1 lowering walk and the proofs layered on it: call, loop,
record and resource facts, a scope-aware version with origin-tagged contexts, and compositional
record-compiler receipts. `Compile/NativePlan`, `Compile/SyntaxComparison`, `Compile/Admission` and other
compiler folders import modules from it, and the
[compiler-export fixtures](../../Examples/CompilerExport/README.md) exercise every subfolder. The
[code map](../../../docs/codemap/README.md) records where new code goes; new `.qppm` to `.qec` pass proofs
go to [Passes](../Passes/README.md).

| Folder | Subject | Entry modules |
|---|---|---|
| [Walk](Walk/README.md) | The reference walk with a threaded compiler context: factors, local sequences, runtime guards, hierarchical bodies, parameter choices, source write effects and loop boundaries. | [CompilerContext](Walk/CompilerContext.lean), [LocalLowering](Walk/Local/LocalLowering.lean), [HierarchicalLowering](Walk/Hierarchical/HierarchicalLowering.lean) |
| [Calls](Calls/) | The QEC calling convention above the walk: call entry and return, binder and record-family substitution, call-local operands, framed protocols and target derivations, public and declaration calls. | [CallConvention](Calls/CallConvention.lean), [CallReturn](Calls/CallReturn.lean), [PublicCall](Calls/PublicCall.lean) |
| [Loops](Loops/) | Loop bodies compiled at symbolic slot positions: body slots and re-entry, compiled iterations, exits and syntax, loop record and port histories, port barriers, loop reservation and declaration ceilings. | [LoopBodyLowering](Loops/LoopBodyLowering.lean), [CompiledLoopContext](Loops/CompiledLoopContext.lean), [LoopReservation](Loops/LoopReservation.lean) |
| [Records](Records/) | Latest-writer semantics of exported records and ports: the record ledger and families, symbolic newest-writer lookup and family selectors, affine loop summaries and call-argument substitution in exported indices. | [RecordLedger](Records/RecordLedger.lean), [RecordFamilies](Records/RecordFamilies.lean), [SymbolicRecordLookup](Records/SymbolicRecordLookup.lean) |
| [Resources](Resources/) | Resource windows and bounds: reservation traversal in the four namespaces, loop resource pitches, resource frames and relocation, and the certified symbolic bound walk. | [ReservationTraversal](Resources/ReservationTraversal.lean), [ResourcePitch](Resources/ResourcePitch.lean), [SymbolicBoundWalk](Resources/SymbolicBoundWalk.lean) |
| [Scoped](Scoped/README.md) | Scope-aware recursive lowering with origin-tagged records, ports and allocation reservations, and the replay, histories and framed decoding it constructs. | [ScopedProgramLowering](Scoped/Program/ScopedProgramLowering.lean), [ScopedRecursiveLowering](Scoped/Recursive/ScopedRecursiveLowering.lean), [ScopedLoopLowering](Scoped/Loop/ScopedLoopLowering.lean) |
| [RecordCompiler](RecordCompiler/README.md) | Compositional receipts on top of the scoped lowering for sequences, retained, counter and descending loops, choices, guards and callee bodies. | [RecordCompilerCertificate](RecordCompiler/RecordCompilerCertificate.lean), [RecursiveRecordCompiler](RecordCompiler/RecursiveRecordCompiler.lean) |

Check: `lake build FormalRV FormalRV.Targets.Examples` builds every module here except
`Loops/DeclarationCeiling`, which is in no build target ([list](../../../docs/codemap/outside_targets.txt));
build it with `lake build FormalRV.Compile.Lowering.Loops.DeclarationCeiling`.
