# Planned move: subject folders for `FormalRV/Compile`

Status: **designed, not applied.** The move needs one build slot and the release of `FormalRV/Compile/ArtifactRead.lean` (claimed in `owners.json`). Plan: `docs/maintenance/REPO_CLEANUP_PLAN_2026-10-02.md`, phase 5.

The 838 flat files go to 25 folders. `Passes/` and `SysPasses/` stay as they are. Namespaces do not change; only module names (import lines and the strings in OCaml emitters, scripts and CI) do. `compile.tsv` is the exact old path to new path list.

The folders are dependency layers: with this assignment no two folders import each other (0 two-way pairs over the 1,482 import edges between flat files, measured on the code map index of 2026-10-03). Two independent designs were compared; the by-pipeline-stage design left 38 two-way pairs.

| Layer | Folder | Files | Purpose | New code that belongs here |
|---|---|---|---|---|
| 1 | `Validation` | 11 | Translation validation of one emitted R1 measurement (lattice-surgery) block, plus the four-namespace call-frame algebra that validation is stated over. | Checks on a single emitted measurement block, merge signs, distinct-parent counting, or the call-frame/band-relocation definitions that ValidationTraversal needs. |
| 2 | `Index` | 5 | Natural-number index normal forms, lexical scope invariance, sum bounds and scalar-environment agreement. | Pure index arithmetic that mentions no artifact, code or execution. |
| 3 | `Code` | 27 | Signed and addressed Pauli matrices and the stabilizer code declaration: interpretation, GF(2) rank certificates, exact encoder isometry and completeness. | Matrix semantics of Pauli words and facts about one code declaration that need neither execution nor block layout. |
| 4 | `Execution` | 34 | Source and target execution semantics and their matching: every *Execution file, simulation laws, encoded/checked execution, guarded, dynamic and parametric replay. | Relational source/target execution rules or replay laws that do not depend on register layouts. |
| 5 | `Artifact` | 13 | Total reader and renderer for emitted .qppm/.qec text and the commands that embed artifact text as Lean data. | Anything that parses, renders, embeds or structurally compares emitted artifact text. |
| 6 | `System/Protocol` | 39 | R2 (.sysprog) protocol-block certificates and the primitives they use: surgery and extraction blocks, check and controlled primitives, key addressing, tensor embedding/permutation, magic delivery ports, the merged-surgery declaration. | Legacy R2 block validation only; new .qec->.sysprog proofs go to SysPasses/. |
| 7 | `Preparation` | 20 | Ideal Kraus models of T/Y/CCZ magic-state preparation and delivery: states, trace, positivity, delivery layout. | Channel-level facts about preparing magic states, before any register chart. |
| 8 | `CodeBlock` | 19 | Certified code blocks: block tensor encoders, matrix encoders, logical encoder search and completeness from rank. | Producers of an encoder or a certified block for a declared code. |
| 9 | `Register` | 86 | Quantum register layouts and observation charts: block registers, inventory layouts, logical subsystems, partial and disjoint layouts, cursor-derived registers, wire observation, signed resource charts and delivery, encoded resets. | Layout, chart or partial-trace lemmas about where logical qubits and resource blocks sit. |
| 10 | `Lowering/Resources` | 15 | Resource windows and bounds: reservation traversal, loop pitch suprema, resource frames and relocation, the certified symbolic bound walk. | Allocation-window, relocation or interval-bound arithmetic shared by lowering and the native plan. |
| 11 | `Source` | 14 | Source side (.qppm): scope, call fuel, index translation, renaming/normalization and compositional source derivations. | Statements about the parsed .qppm program alone that need no compiler context: scope, hygiene, renaming, source composition. |
| 12 | `Lowering/Records` | 21 | Exported record ledger: newest-writer histories, record families, symbolic last-writer lookup, affine loop summaries, port history, call-argument substitution in exported indices. | Facts about which write a record or port read sees, independent of the lowering walk. |
| 13 | `Target` | 14 | Target side (.qec) compositional decoding: target fuel, composition, continuation, derivation producers, sparse replay with reservation gaps. | Decoding receipts for emitted QEC trees that do not compare against a lowering result. |
| 14 | `FileCertificate` | 31 | Whole-file quantum certificates: file structure, coverage, probability, fuel independence, decoded-artifact endpoints, cursor replay over a file. | A proof-producing endpoint that certifies one complete file; nothing reusable below it belongs here. |
| 15 | `Injection` | 27 | Consumption of magic states: exact channel equations for T/Y injection and quarter rotations with external records, and the selected-data instruments built on them. | Exact channel equations for injection or rotation capsules. |
| 16 | `Lowering/Walk` | 65 | Lean reference of the R1 lowering walk with a threaded compiler context: factors, local sequences, guards, hierarchical bodies, parameter choices, source write effects, loop entry and binder contexts. | Legacy reference-walk lemmas below the scope-aware mirror; new .qppm->.qec proofs go to Passes/. |
| 17 | `Lowering/Calls` | 19 | QEC calling convention above the walk: call return and binder substitution, local operands, framed operand normalization, public and declaration calls. | Call entry/return transport that needs the compiler context but not the scope-aware mirror. |
| 18 | `Lowering/Loops` | 24 | Loop body lowering: body slots and re-entry, compiled loop iterations and exits, loop record/port histories, port barriers, loop reservation and declaration ceilings. | Loop iteration, slot or port-barrier lemmas for the unscoped walk. |
| 19 | `Lowering/Scoped` | 126 | Scope-aware mirror of the lowering walk with origin-tagged records and ports: every Scoped*/Placed* file plus the recursive record histories and relocated surgery they depend on. | Nothing new (expansion paused 2026-09-16); a file belongs here if it is named Scoped*/Placed* or imports one. |
| 20 | `SyntaxComparison` | 16 | Finite structural comparison of a lowering result against emitted .qec body syntax: per-construct matchers, replay equivalence, target body production and shape inversion. | Matchers between a lowering result and emitted syntax. |
| 21 | `Lowering/RecordCompiler` | 47 | Compositional record-compiler receipts on top of the scoped mirror: record contexts, receipt composition for loops, choices, counter and descending loops, call entry and callee-body construction. | Nothing new; top of the paused parallel Lean compiler. |
| 22 | `Admission` | 21 | Lean twins of the per-concern OCaml admission checks named in emitted certificates: .qec scope, families and capacities, the recursion contract (ranked calls, resource envelope, reported multiplicity), source passes. | A Lean twin of an OCaml admission module (qec_*.ml, recursive_contract.ml, qppm_admission.ml). |
| 23 | `Extraction` | 15 | Syndrome extraction and maintenance: direct, scheduled, signed and contracted extraction, storage bands, measurement counts, decoder resources, explicit maintenance checks. | Extraction-circuit, decode-resource or idle-maintenance checks for a code block. |
| 24 | `System/Physical` | 97 | R2 physical execution certificates: native-address frame execution, guard assembly, physical instruments and channels, preparation plans, encoder Clifford words, decode scope. All 97 files are outside the root build. | Legacy R2 (rules2.ml) execution evidence only; new .qec->.sysprog proofs go to SysPasses/. |
| 25 | `NativePlan` | 32 | Validation of the plan exported by the actual OCaml lowering walk and its call-graph resource composition; the authoritative R1 endpoint. | Checks over the exported lowering-plan schema; a new module name must also be added to lowering_plan_export.ml or CheckQecPlan.ps1 if it is emitted. |

## Rules

Ordered regexes over the file basename; the first match wins.

| # | Regex | Folder |
|---|---|---|
| 1 | `^MagicStatePermutation$` | `Preparation` |
| 2 | `^Maintenance(Primitives&#124;Quantum)$` | `Extraction` |
| 3 | `^ReachableMergeSigns$` | `Validation` |
| 4 | `^ScalarEnvironmentAgreement$` | `Index` |
| 5 | `^(SparsePreparationLoop&#124;DeclarationCeiling)$` | `Lowering/Loops` |
| 6 | `^(ParentCount&#124;CallFrame&#124;FrameComposition&#124;BandRelocation)$` | `Validation` |
| 7 | `^((Source&#124;Target)Execution&#124;Preparation(Execution&#124;Match&#124;Observation)&#124;ObservedPreparationExecution&#124;AddressedExecution&#124;SurgeryEmission&#124;DynamicFileScope&#124;RankedExecution)$` | `Execution` |
| 8 | `^CheckedPreparationExecution$` | `Preparation` |
| 9 | `^(CanonicalLogicalAction&#124;CodeBasisDimension&#124;EncoderCompletenessFromRank&#124;LogicalProjectorExistence)$` | `CodeBlock` |
| 10 | `^(MergedDeclaration(Rank&#124;Semantics)&#124;CheckedMergedDeclaration&#124;AllocationExtent&#124;ServicePorts)$` | `System/Protocol` |
| 11 | `^(CanonicalPreparationChart&#124;EmittedSignedDelivery&#124;PreparationLayoutComplete&#124;VirtualLayout&#124;ResourceRebinding&#124;AmbientCommutation&#124;Addressed(ActionComplete&#124;TensorTransport))$` | `Register` |
| 12 | `^DisjointHelperObservation$` | `Injection` |
| 13 | `^(CallSubstitution&#124;ScopedRecordOrigins&#124;PortHistory&#124;LoopLatestWriter&#124;LoopRecordSummary&#124;AffineLoop\w*)$` | `Lowering/Records` |
| 14 | `^(ScopedParentCount&#124;RelocatedParentCount&#124;LogicalRelocation&#124;ProgramRelocation&#124;AffinePlacement&#124;TableMaxReadControls)$` | `Lowering/Resources` |
| 15 | `^(CallScopeBoundary&#124;LoopRenaming)$` | `Source` |
| 16 | `^(TraversalCoverage&#124;SparseReplayQuantum&#124;InventoryExecutionProperties&#124;Cursor(Reachability&#124;ReplayLocals&#124;ReplayProbability&#124;FileExecution))$` | `FileCertificate` |
| 17 | `^(ZeroFrame&#124;LoopEntry&#124;LoopReentryContext&#124;LoopBinderContext&#124;SurgeryComposition&#124;SparseLoweringHistory&#124;SparseSourceEffects&#124;RecordFamily(BinderContext&#124;Guards)&#124;RecursiveChoice\w*&#124;Source(Effects&#124;ContextTransport&#124;Counter(Context&#124;Expansion)&#124;ExpansionTransport))$` | `Lowering/Walk` |
| 18 | `^(RecordFamilySubstitution&#124;LoopSourceContext&#124;ReturnedRecordBinder)$` | `Lowering/Calls` |
| 19 | `^(IndexIncrement&#124;Bounded\w*)$` | `Lowering/Loops` |
| 20 | `^(Recursive(Record(?!Compiler)&#124;ContextTransport&#124;CallReturn&#124;ReturnHistory&#124;PortReturnHistory&#124;StubReturn)\w*&#124;Call(RangeFraming&#124;SurgeryCorrespondence)&#124;SourceReplayTransport&#124;TargetReplayTransport&#124;OriginAllocationLedger&#124;RelocatedSurgery\w*)$` | `Lowering/Scoped` |
| 21 | `^(NestedReplayEquivalence&#124;FlatBodyComparison&#124;ComparedProgramSyntax&#124;CanonicalProtocolNormalization&#124;ReplayAllocationTransport&#124;ResourceContract&#124;Target(Replay&#124;BodyProduction&#124;ShapeInversion)\w*)$` | `SyntaxComparison` |
| 22 | `^(RecordChoiceSyntax&#124;LinkedCallRecordReturn&#124;DeclaredCallSignature&#124;LoopPairContext&#124;PlacedPairAdmission&#124;ScopedCounterBudget&#124;RecursiveRecordCompiler&#124;CallFrameEntry&#124;CallHiddenContext&#124;SourceCounterReplay&#124;(Linked&#124;Declared)RecordCompilerCertificate&#124;Call(Body&#124;Entry)\w*&#124;SymbolicCall\w*&#124;Descending\w*&#124;Counter\w*)$` | `Lowering/RecordCompiler` |
| 23 | `^(CallSummary&#124;EmittedExtraction&#124;Qec(CallRecords&#124;PhysicalCapacity))$` | `NativePlan` |
| 24 | `^(SelfCallMultiplicity&#124;SourcePasses)$` | `Admission` |
| 25 | `^(DirectFrame&#124;PublicFrame&#124;FrameTraversal(Bounds)?&#124;Qec(ControlEffects&#124;FrameControl&#124;ReadoutControl&#124;SystemControl)&#124;Preparation(Region&#124;RolePermutation&#124;SourceRegion)&#124;WireObservation(Native&#124;Pauli)&#124;SystemLoopFrames)$` | `System/Physical` |
| 26 | `^(Index\w*&#124;MachineResourceProduct)$` | `Index` |
| 27 | `^(TranslationValidation&#124;Validat\w*)$` | `Validation` |
| 28 | `^Artifact(Data&#124;IndexChars&#124;IndexParse&#124;Lines&#124;Metadata&#124;Read&#124;Reflection&#124;RenderChunks&#124;SourceText&#124;Surface&#124;Text&#124;TextChunks)$&#124;^SourceFileEquality$` | `Artifact` |
| 29 | `^System(Surgery&#124;Tensor&#124;Primitive$&#124;PhasePrimitive&#124;Controlled&#124;Sites&#124;Extraction&#124;Consumer&#124;Magic&#124;DeliveryPorts&#124;Selectors&#124;Presence&#124;Traversal&#124;WrapperScope&#124;Key&#124;Check&#124;BlockBinding&#124;AddressedSurgery)` | `System/Protocol` |
| 30 | `^(System&#124;Encoder&#124;SignedEncoder)` | `System/Physical` |
| 31 | `^Native` | `NativePlan` |
| 32 | `^(Qec&#124;Ranked&#124;Reported&#124;RecursiveResource)` | `Admission` |
| 33 | `^(Extraction&#124;(Direct&#124;Contracted&#124;Scheduled&#124;Signed)Extraction$)` | `Extraction` |
| 34 | `^\w*SyntaxComparison$` | `SyntaxComparison` |
| 35 | `^(RecordCompiler&#124;RecordContext)` | `Lowering/RecordCompiler` |
| 36 | `^(Scoped&#124;Placed(?!BlockEncoding))` | `Lowering/Scoped` |
| 37 | `^(Call&#124;Framed&#124;DeclarationCall$&#124;ConstructedCallHistory$&#124;OpaqueRecords$&#124;PublicCall$)` | `Lowering/Calls` |
| 38 | `^(Loop&#124;CompiledLoop&#124;PortBarrier&#124;SingleTripLoop$)` | `Lowering/Loops` |
| 39 | `^(Record&#124;Symbolic(?!Bound))` | `Lowering/Records` |
| 40 | `^(Local&#124;Hierarchical&#124;Choice&#124;Guard(Exports&#124;Lowering)$&#124;LoweringHistory$&#124;CompilerContext$&#124;ContextHistory$&#124;Family(Compiler&#124;Sparse)Context$&#124;EmbeddedContext$&#124;EnvironmentTransport$&#124;FactorCompilation$&#124;PortPreparation$&#124;PredicateLowering$&#124;ProductionPredicate$&#124;Effect)` | `Lowering/Walk` |
| 41 | `^(Resource(?!Reset)&#124;Reservation&#124;Bound&#124;SymbolicBound)` | `Lowering/Resources` |
| 42 | `^Source` | `Source` |
| 43 | `^(Target&#124;Sparse(?!EncodingCompleteness))` | `Target` |
| 44 | `^(Artifact&#124;CheckedArtifact$&#124;Decoded&#124;CanonicalDecoded&#124;CertifiedFuel$&#124;EncodedArtifact$&#124;ExecutionCertification$&#124;DynamicFile&#124;File&#124;ParametricFile&#124;Physical(Action&#124;File)&#124;Constructed)` | `FileCertificate` |
| 45 | `^(Canonical(CompatibleAxes&#124;DataDiscard&#124;HelperDiscard&#124;Injection&#124;PaddedOperator&#124;Quarter&#124;Rotation&#124;TComposition&#124;TResetChannel)&#124;Certified(Injection&#124;Rotation)Instrument$&#124;External&#124;InjectionRecordInstrument$&#124;NamedInjectionPreparation$&#124;Selected&#124;RotationMatching$)` | `Injection` |
| 46 | `^(ExactMatrix&#124;BlockEncoding&#124;(Fast)?CertifiedCodeBlock$&#124;CodeBlockProducer$&#124;LogicalEncoder)` | `CodeBlock` |
| 47 | `^(Cursor&#124;Block&#124;Inventory&#124;LogicalSubsystem&#124;PartialLogical&#124;Disjoint&#124;InitialLogicalLayout$&#124;FlatAncillaLayout$&#124;LayoutSearch$&#124;PlacedBlockEncoding$&#124;WireObservation&#124;Signed(Resource&#124;CCZ&#124;PlacedDelivery&#124;Delivery)&#124;SpectatorReset$&#124;ResetComposition$&#124;Encoded\w*Reset$)` | `Register` |
| 48 | `^(Preparation&#124;Prepared&#124;PhysicalPreparation$&#124;KrausDiagram$&#124;Canonical(Delivery&#124;Preparation))` | `Preparation` |
| 49 | `^(Execution&#124;CheckedExecution$&#124;EncodedExecution$&#124;EncodingSimulation$&#124;Dynamic&#124;Guarded&#124;Parametric&#124;Canonical(Input&#124;SourceExecution)$)` | `Execution` |
| 50 | `^(AddressedPauliMatrix$&#124;Pauli&#124;Code&#124;Fast&#124;Exact&#124;Encoding&#124;LogicalCommutation$&#124;DeclaredLogicalMatrices$&#124;MergedRank$&#124;Canonical(Product&#124;Stabilizer)$&#124;Signed(PauliMatrix&#124;CodespaceExistence)$&#124;SparseEncodingCompleteness$&#124;RotationPrimitive$)` | `Code` |
