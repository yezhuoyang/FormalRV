# Broken modules: fix or retire (2026-10-03)

**Outcome (2026-10-03 22:30):** formalrv-46 claimed and fixed 14 modules (DJ and Grover `ArtifactIsTheCompilation`, `QParamSpec/ParserCheck`, `Descent/CallInv`, `CircSubst`, `CircBaseComCongr`, nine `Arithmetic/Corpus` modules). No other session claimed any. The other 77 and the 71 modules that import them were retired to `archive/broken_2026_10_03` (`f70e6f67`). The verification build has every aggregator target green.

User decision (2026-10-03): a module that fails in a build target is legacy. Each one is either **fixed by a session that claims it** or **retired to `archive/`** together with the modules blocked behind it. Unclaimed modules are retired after the deadline.

**How to claim:** add an entry to `docs/codemap/owners.json` with `"rule": "fixing broken module (2026-10-03)"` and the module paths, and message formalrv-83. A claim means you fix it within a day or retire it yourself. **Deadline for claims: 2026-10-03 16:00.**

All 83 also failed in the full-tree builds of 2026-10-02 and 2026-10-03 (`docs/codemap/known_failures.tsv`). "Blocked" counts the modules that import it, directly or transitively, and therefore cannot build either; retiring a module retires them too, except aggregators, which only lose the import line.

| Area | Module | First error | Blocked | Target |
|---|---|---|---|---|
| Arithmetic.Corpus | `Arithmetic.Corpus.CorpusArithModMult` | qparmspec_defs: FormalRV/Arithmetic/ModMult/modmult.prog REFUSED — `if` without `then`: if y | 1 | core |
| Arithmetic.Corpus | `Arithmetic.Corpus.CorpusArithResourceModExp` | Ambiguous term | 1 | core |
| Arithmetic.Corpus | `Arithmetic.Corpus.CorpusArithResourceSmall` | qparmspec_defs: FormalRV/Arithmetic/ModMult/modmult.prog REFUSED — `if` without `then`: if y | 7 | core |
| Audit.Semantic | `Audit.Semantic.Shared.Composition.SpecSatWeld` | Type mismatch | 0 | AuditShared |
| Audit.Vanilla | `Audit.Vanilla.Resource.Logical.SystemBounds.PPMCountSym` | Tactic `rewrite` failed: Did not find an occurrence of the pattern | 0 | Vanilla |
| Audit.Vanilla | `Audit.Vanilla.Resource.System.ShorSysObligations` | sys_def: FormalRV/Examples/Shor/Shor.sysprog REFUSED — instruction must begin with `@`: `codes:` | 0 | Vanilla |
| Compile | `Compile.RecursiveChoiceBounds` | `FormalRV.Compile.ReservationTraversal.Window.widen` has already been declared | 3 | Examples |
| Compile | `Compile.SelectorSyntaxComparison` | Alternative `src` has not been provided | 21 | core |
| Descent | `Descent.CallInv` | 'show' tactic failed, pattern | 4 | core |
| Examples.CallSummaries | `Examples.CallSummaries.Audit` | no such `.prog` file: tried `FormalRV/Examples/CallSummaries/Before/data_family.qppm` and `FormalRV/Examples/F | 0 | Examples |
| Examples.CodeSelection | `Examples.CodeSelection.Audit` | no such file or directory (error code: 4294963238) | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.CheckedDescendingNested` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.CheckedDescendingReturn` | Type mismatch | 4 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedChoiceRecordContext` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedDescendingResources` | Type mismatch | 1 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedEmbeddedRecordContext` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedGuardedRecordContext` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedRecordContext` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedRecursiveDispatch` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedRecursiveJoins` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedRecursiveLoopBody` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.GeneratedRecursiveLoopReturn` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.LoopChoiceContinuationChecks` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.LoopContinuationChecks` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.NativeLoweringPlanChecks` | unsolved goals | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.NativePlanRecordControls` | Missing cases: | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.NestedIndexedRecordSelectors` | Type mismatch | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.NestedRecordSummaries` | Type mismatch | 2 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.RankedLookupCalls` | Type mismatch | 1 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.RecursiveResourceExamples` | Not a definitional equality: the left-hand side | 0 | Examples |
| Examples.CompilerExport | `Examples.CompilerExport.SurgeryResourceCertificate` | Tactic `decide` proved that the proposition | 8 | Examples |
| Examples.ContractedExtraction | `Examples.ContractedExtraction.Audit` | Tactic `decide` proved that the proposition | 2 | Examples |
| Examples.ControlScope | `Examples.ControlScope.Rotation` | (no error line found) | 3 | Examples |
| Examples.DJ | `Examples.DJ.ArtifactIsTheCompilation` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.DeliveryPorts | `Examples.DeliveryPorts.FactoryAudit` | Tactic `decide` proved that the proposition | 0 | Examples |
| Examples.DeliveryPorts | `Examples.DeliveryPorts.ServicePortsAudit` | Tactic `decide` proved that the proposition | 0 | Examples |
| Examples.GlobalCapacity | `Examples.GlobalCapacity.LookupSource` | (no error line found) | 2 | Examples |
| Examples.GlobalCapacity | `Examples.GlobalCapacity.LookupText` | no such file or directory (error code: 4294963238) | 1 | Examples |
| Examples.GlobalCapacity | `Examples.GlobalCapacity.OriginalLookupExampleScope` | (no error line found) | 0 | Examples |
| Examples.GlobalCapacity | `Examples.GlobalCapacity.OriginalLookupScope` | (no error line found) | 2 | Examples |
| Examples.GlobalCapacity | `Examples.GlobalCapacity.Renamed` | (no error line found) | 2 | Examples |
| Examples.Grover | `Examples.Grover.ArtifactIsTheCompilation` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.PauliCond | `Examples.PauliCond.Resource` | Unknown constant `FormalRV.QParamSpec.Basis.PopcountCostBasis.toN_natCast` | 1 | Examples |
| Examples.Primer | `Examples.Primer.NparHPin` | Not a definitional equality: the left-hand side | 6 | Examples |
| Examples.QParamPPM | `Examples.QParamPPM.ZZResourceCertificate` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.RecursionAdmission | `Examples.RecursionAdmission.Helper` | (no error line found) | 2 | Examples |
| Examples.ResourceComposition | `Examples.ResourceComposition.MultiLogical` | (no error line found) | 3 | Examples |
| Examples.ResourceComposition | `Examples.ResourceComposition.Recursive` | (no error line found) | 8 | Examples |
| Examples.ResourceComposition | `Examples.ResourceComposition.Table` | (no error line found) | 6 | Examples |
| Examples.Shor | `Examples.Shor.OutcomeCompilationBudget` | Not a definitional equality: the left-hand side | 0 | Examples |
| Examples.SourceNormalization | `Examples.SourceNormalization.Nested` | Tactic `rfl` failed: The left-hand side | 1 | Examples |
| Examples.SourceNormalization | `Examples.SourceNormalization.Shadowed` | Tactic `rfl` failed: The left-hand side | 1 | Examples |
| Examples.SourcePasses | `Examples.SourcePasses.ArtifactAudit` | no such file or directory (error code: 4294963238) | 0 | Examples |
| Examples.SourcePasses | `Examples.SourcePasses.Audit` | no such `.prog` file: tried `FormalRV/Examples/SourcePasses/Before/duplicate_formals.qppm` and `FormalRV/Examp | 0 | Examples |
| Examples.SystemDemos | `Examples.SystemDemos.Proof` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.SystemDemos | `Examples.SystemDemos.ResourceControls` | Application type mismatch: The argument | 0 | Examples |
| Examples.SystemResources | `Examples.SystemResources.GadgetLoop` | Tactic `decide` proved that the proposition | 2 | Examples |
| Examples.SystemResources | `Examples.SystemResources.LoopMerge` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.SystemResources | `Examples.SystemResources.Pauli` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.SystemResources | `Examples.SystemResources.PauliCall` | Tactic `decide` proved that the proposition | 2 | Examples |
| Examples.SystemResources | `Examples.SystemResources.PauliCond` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.SystemResources | `Examples.SystemResources.PauliLoop` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.SystemResources | `Examples.SystemResources.PauliSeq` | Tactic `decide` proved that the proposition | 1 | Examples |
| Examples.SystemResources | `Examples.SystemResources.Readout` | Tactic `decide` proved that the proposition | 2 | Examples |
| PPM | `PPM.Proofs.PPMSyntaxPins` | Tactic `decide` proved that the proposition | 0 | core |
| QEC.Kernel | `QEC.Kernel.Bridge` | Alternative `frame` has not been provided | 0 | core |
| QEC.Kernel | `QEC.Kernel.MagicWeld` | Missing cases: | 0 | core |
| QEC.Kernel | `QEC.Kernel.Refinement` | Missing cases: | 0 | core |
| QEC.Parametric | `QEC.Parametric.RenderCheck` | Not a definitional equality: the left-hand side | 0 | core |
| QParam | `QParam.Ex2_Adder` | could not synthesize default value for parameter 'hr' using tactics | 3 | core |
| QParam | `QParam.Ex3_MeasUncompute` | unsolved goals | 2 | core |
| QParam | `QParam.Ex4_CtrlInvEmbed` | Unknown identifier `invFreeBody` | 1 | core |
| QParam | `QParam.Ex5_CallCapture` | could not synthesize default value for parameter 'hr' using tactics | 2 | core |
| QParam | `QParam.ExD_CtrlEmbedIte` | Application type mismatch: The argument | 1 | core |
| QParamSpec | `QParamSpec.ParserCheck` | ⚠⚠ .prog ACCEPTANCE FAILED: | 1 | core |
| Shor.Program | `Shor.Program.CostSymFast` | Alternative `ifLt` has not been provided | 0 | core |
| Shor.ProgramAdapters | `Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering` | Not a definitional equality: the left-hand side | 0 | core |
| Shor.ProgramAdapters | `Shor.ProgramAdapters.GE2021.LoopLeafSemantics` | Unknown constant `FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep_c_equiv_measBitUncomput | 2 | core |
| Shor.ProgramAdapters | `Shor.ProgramAdapters.GE2021.StraightLineLeafSemantics` | Unknown identifier `FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gateShift_zero` | 0 | core |
| Shor.ProgramAdapters | `Shor.ProgramAdapters.GE2021.Unlookup.SweepDeferral` | Type mismatch | 2 | core |
| Shor.ProgramAdapters | `Shor.ProgramAdapters.Semantics.Pair.CircPairFragment` | Type mismatch | 0 | core |
| System | `System.ShorSchedule` | Function expected at | 0 | core |
| System | `System.SurfacePPMListing` | Unknown constant `FormalRV.System.SysProg.SysOpKind.transit` | 0 | core |
