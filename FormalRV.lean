-- DEFAULT BUILD TARGET (core): the language stack, the compiler proofs, Shor, Arithmetic and QEC.
-- Examples and the paper audits are separate targets under FormalRV/Targets/ (target split of 2026-10-03):
--   lake build FormalRV.Targets.All         everything (what `lake build` built before the split)
--   lake build FormalRV.Targets.Examples    regression examples and compiler fixtures
--   lake build FormalRV.Targets.<Paper>     Gidney2025, GidneyEkera2021, CainXu2026, Vanilla, AuditShared
-- Add an import here only for a general (non-example, non-paper) module; add example and audit modules to
-- the matching FormalRV/Targets/*.lean file. See docs/codemap/README.md.
/-
  FormalRV -- formally-verified resource estimation for fault-tolerant Shor.

  The library is ONE parametric language, carried across four layers, each with its
  own specification language:

      QParam  ->  QParamPPM  ->  QParamQEC  ->  QParamSys
      .prog       .qppm          .qec           .sysprog

  A program is TEXT on disk.  Lean parses it; nothing here defines a program or a
  specification directly in Lean.  `FormalRV/Examples/` holds one folder per example,
  each owning its artifacts and its own proofs -- see `FormalRV/Examples/README.md`.
-/

-- L1 source language: the `.prog` AST, parser, elaborator and cost model.
import FormalRV.QParam

-- The specification language over `.prog` (assumes/ensures/outcomes/resource).
import FormalRV.QParamSpec

-- L2 `.qppm`: Pauli-product measurement programs, parser + renderer + compiler.
import FormalRV.QParamPPM.DictBridge
import FormalRV.QParamPPM.Render

-- The specification language at the `.qppm` layer.
import FormalRV.QParamSpecPPM.Surface.Census
import FormalRV.QParamSpecPPM.Capsules.CliffordBranches
import FormalRV.QParamSpecPPM.Pins.Pins
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpecPPM.Surface.SynthError
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpecPPM.Surface.NoiseSurface
import FormalRV.QParamSpecPPM.Semantics.ApproximateObligation
import FormalRV.QParamSpecPPM.Certificates.CertifiedObligation
import FormalRV.QParamSpecPPM.Certificates.FlushCertificate
import FormalRV.QParamSpecPPM.Allocator.AllocatorStructure
import FormalRV.QParamSpecPPM.Certificates.PendingCertifiedSpec
import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation
import FormalRV.QParamSpecPPM.CompilationClauses.SemanticCompilationWithRecords
import FormalRV.QParamSpecPPM.CompilationClauses.ApproximateSourceCompilation
import FormalRV.QParamSpecPPM.Semantics.ProbabilityBudgetExpression
import FormalRV.QParamSpecPPM.Surface.OutcomeErrorEmission
import FormalRV.QParamSpecPPM.Capsules.HCompilerCertificate
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionary
import FormalRV.QParamSpecPPM.Capsules.BuiltinRotationCapsules
import FormalRV.QParamSpecPPM.Capsules.GenericFrameCapsule
import FormalRV.QParamSpecPPM.Capsules.GenericQuarterCapsule
import FormalRV.QParamSpecPPM.Capsules.GenericTCapsule
import FormalRV.QParamPPM.CczTeleport.Ideal
import FormalRV.QParamPPM.CczTeleport.Invis
import FormalRV.QParamPPM.CczTeleport.Unitary
import FormalRV.QParamPPM.CczTeleport.Junk
import FormalRV.QParamPPM.CczTeleport.HConj
import FormalRV.QParamPPM.CczTeleport.HQuarter
import FormalRV.QParamPPM.CczTeleport.Block2
import FormalRV.QParamPPM.CczTeleport.CcxCapsule
import FormalRV.QParamPPM.CczTeleport.CcxIdeal
import FormalRV.QParamPPM.CczTeleport.CcxFacts
import FormalRV.QParamPPM.CczTeleport.Fresh
import FormalRV.QParamPPM.CczTeleport.AutoAlgebra
import FormalRV.QParamPPM.CczTeleport.AutoSteps
import FormalRV.QParamPPM.CczTeleport.AutoPrep
import FormalRV.QParamPPM.CczTeleport.AutoChannel
import FormalRV.QParamPPM.CczTeleport.AutoKraus
import FormalRV.QParamPPM.CczTeleport.AutoBody
import FormalRV.QParamPPM.CczTeleport.AutoCapsule
import FormalRV.QParamPPM.CczTeleport.AutoJunk
import FormalRV.QParamPPM.CczTeleport.AutoCcx
import FormalRV.QParamPPM.CczTeleport.AutoCcxCapsule
import FormalRV.QParamPPM.CczTeleport.AutoInvis
import FormalRV.QParamPPM.CczTeleport.AutoCcxFacts
import FormalRV.QParamSpecPPM.Capsules.TFrameClosure
import FormalRV.QParamSpecPPM.Capsules.MeasurementCapsule
import FormalRV.QParamSpecPPM.Capsules.ConditionalCapsule
import FormalRV.QParamSpecPPM.Capsules.ConditionalFrameClosure
import FormalRV.QParamPPM.TRecordAllocation

-- L3 `.qec`: the logical QEC program, parser + renderer + lowering.
import FormalRV.QParamQEC.Examples
import FormalRV.QParamQEC.FilePins
import FormalRV.QParamQEC.FromQecPins
import FormalRV.QParamQEC.LayoutPins

-- The shared symbolic-arithmetic normal form (docs/design/SYMBOLIC_ARITHMETIC_PLAN.md):
-- the verified normaliser, its shape pins, and the bridges from `GExpr` and `IdxExpr`.
import FormalRV.Core.Symbolic.Pins
import FormalRV.Core.Symbolic.Canon
import FormalRV.Core.Symbolic.EvalSimp
import FormalRV.Core.Symbolic.EvalSimpCore
import FormalRV.Core.Symbolic.EvalSimpEnv
import FormalRV.Core.Symbolic.EvalSimpEnvSet
import FormalRV.Core.Symbolic.TacticPins

-- Wire permutations (2026-10-20): the basis permutation of a wire permutation conjugates the
-- padded gates, and renaming a program's wires conjugates its channel, measured wires included.
import FormalRV.QParam.RenameSemantics
import FormalRV.QParamPPM.CanonExprs
import FormalRV.QParamSpec.Basis.SExprNatPins
import FormalRV.QParamQEC.OfGExprPins
import FormalRV.QParamQEC.Render
import FormalRV.QParamQEC.ResourceModelPins
import FormalRV.QParamQEC.StatementsPins
import FormalRV.QParamQEC.SurfaceFill

-- The specification language at the `.qec` layer.
import FormalRV.QParamSpecQEC.Pins

-- L4 `.sysprog`: the physical system program, parser + renderer + round-trip.
import FormalRV.QParamSys.RoundTrip
import FormalRV.QParamSys.ChunkedRoundTrip

-- The specification language at the `.sysprog` layer.
import FormalRV.QParamSpecSys.Core.BoundsProofs
import FormalRV.QParamSpecSys.Tests.ControlTests
import FormalRV.QParamSpecSys.Core.OccupancyProofs

-- One folder per example: its artifacts and its own proofs (see Examples/README.md).

-- The per-paper lanes, stated against the parsed artifacts.

-- Descent between layers: circuit -> rotations -> PPM.
import FormalRV.Descent.EmitterGadgetSoundness
import FormalRV.Descent.LowerFlatNDenote
import FormalRV.Descent.MeasureStage
import FormalRV.Descent.PPMLoopCallRules
import FormalRV.Descent.PushEmbed
import FormalRV.Descent.SuccessBound
-- The .prog -> .qppm front end as passes of inference rules (docs/design/PROG_TO_QPPM_PASSES.md).
import FormalRV.Descent.Passes.Rules
import FormalRV.Descent.Passes.Allocation
import FormalRV.Descent.Passes.Interval
import FormalRV.Descent.Passes.AllocFunction
import FormalRV.Descent.Passes.Kernel
import FormalRV.Descent.Passes.Printed
import FormalRV.Descent.Passes.CczLeaf.Text
import FormalRV.Descent.Passes.CczLeaf.Alloc
import FormalRV.Descent.Passes.CczLeaf.Channel
import FormalRV.Descent.Passes.CczLeaf.Sound
import FormalRV.Descent.Passes.CczLeaf.CcxText
import FormalRV.Descent.Passes.CczLeaf.CcxAlloc
import FormalRV.Descent.Passes.CczLeaf.CcxChannel
import FormalRV.Descent.Passes.CczLeaf.CcxSound
import FormalRV.Descent.Passes.CczLeaf.AccxText
import FormalRV.Descent.Passes.CczLeaf.AccxAlloc
import FormalRV.Descent.Passes.CczLeaf.AccxChannel
import FormalRV.Descent.Passes.CczLeaf.AccxSound
import FormalRV.Descent.Passes.CczLeaf.Mixed
import FormalRV.Descent.Passes.CczLeaf.Blocks
import FormalRV.Descent.Passes.CczLeaf.Level
import FormalRV.Descent.Passes.CczLeaf.Call
import FormalRV.Descent.Passes.CczLeaf.Program
import FormalRV.Descent.Passes.CczLeaf.LocW
import FormalRV.Descent.Passes.CczLeaf.LocLevel
import FormalRV.Descent.Passes.CczLeaf.CliffordT
import FormalRV.Descent.Passes.CczLeaf.Counts
import FormalRV.Descent.Passes.Semantics
import FormalRV.Descent.Passes.ScopedLeaf
import FormalRV.Descent.Passes.Regroup
import FormalRV.Descent.Passes.Ground
import FormalRV.Descent.Passes.GroundScope
import FormalRV.Descent.Passes.GroundSource
import FormalRV.Descent.Passes.GroundPacket
import FormalRV.Descent.Passes.GroundLeaf
import FormalRV.Descent.Passes.GroundItems
import FormalRV.Descent.Passes.GroundSound
import FormalRV.Descent.Passes.GroundPrint
import FormalRV.Descent.Passes.GroundEndpoint
import FormalRV.Descent.Passes.SourceSubst
import FormalRV.Descent.Passes.GroundCall
import FormalRV.Descent.Passes.GroundProgram
import FormalRV.Descent.Passes.ObsError
import FormalRV.Descent.Passes.ObsBasic
import FormalRV.Descent.Passes.ObsCapsule
import FormalRV.Descent.Passes.ObsLeaves
import FormalRV.Descent.Passes.GroundBudget
import FormalRV.Descent.Passes.GroundSynth
import FormalRV.Descent.Passes.SynthWitness
import FormalRV.Descent.Passes.GroundAdmit
import FormalRV.Descent.Passes.SpecTransport
import FormalRV.Descent.Passes.GroundSpec
import FormalRV.Descent.Passes.PauliQuat
import FormalRV.Descent.Passes.ExactQuat
import FormalRV.Descent.Passes.RotBlock
import FormalRV.Descent.Passes.CliffordTCerts
import FormalRV.Descent.Passes.CliffordTChecks1
import FormalRV.Descent.Passes.CliffordTChecks2
import FormalRV.Descent.Passes.CliffordTChecks3
import FormalRV.Descent.Passes.CliffordTPolicy
import FormalRV.Descent.Passes.CliffordTSpec
import FormalRV.Descent.Passes.BudgetCount
import FormalRV.Descent.Passes.CliffordTEndpoint
import FormalRV.Descent.Passes.AdmitContract
import FormalRV.Descent.Passes.TraceNorm
import FormalRV.Descent.Passes.TraceNormSpec
import FormalRV.Descent.Passes.RequestCount
import FormalRV.Descent.Passes.RequestBudget
import FormalRV.Descent.Passes.CliffordTDepth
import FormalRV.Descent.Passes.LogicalNoise
import FormalRV.Descent.Passes.LocationNoise
import FormalRV.Descent.Passes.FrameConjugation
import FormalRV.Descent.Passes.NoisySpec
import FormalRV.Descent.Passes.NoiseCount
import FormalRV.Descent.Passes.CliffordTNoise
import FormalRV.Descent.Passes.NoiseRender
import FormalRV.Descent.Passes.NoisyCongr
import FormalRV.Descent.Passes.NoisyPrinted
import FormalRV.Descent.Passes.WindowBudget
import FormalRV.Descent.Passes.GroundMixed
import FormalRV.Descent.Passes.LocatedNoise
import FormalRV.Descent.Passes.LocatedIdeal
import FormalRV.Descent.Passes.LocatedAdmit
import FormalRV.Descent.Passes.SpecText
import FormalRV.Descent.Passes.DefCongrExt
import FormalRV.Descent.Passes.GadgetRow
import FormalRV.Descent.Passes.GadgetRowGiven
import FormalRV.Descent.Passes.LibRows
import FormalRV.Descent.Passes.LibRowsRead
import FormalRV.Descent.Passes.P2b
import FormalRV.Descent.Passes.P2bSlots
import FormalRV.Descent.Passes.P2bEndpoint
import FormalRV.Descent.Passes.P2bContract.Check

-- QEC codes, kernel and semantics backing the `.qec` layer.
import FormalRV.QEC.Circuit.DecodePayload
import FormalRV.QEC.Codes.LiftedProduct.LPCheckCount
import FormalRV.QEC.Kernel.ExtractionWeld
import FormalRV.QEC.Kernel.Independence
import FormalRV.QEC.Kernel.LPPPM
import FormalRV.QEC.Kernel.LPWeight
import FormalRV.QEC.Kernel.LowerCorrect
import FormalRV.QEC.Kernel.Sensitivity
import FormalRV.QEC.Kernel.ShorBoard
import FormalRV.QEC.Kernel.SystemGaps
import FormalRV.QEC.Kernel.Timing
import FormalRV.QEC.Parametric.Adversarial
import FormalRV.QEC.Parametric.LoopSound
import FormalRV.QEC.Semantics.BatchSem
import FormalRV.QEC.Semantics.BatchWitness
import FormalRV.QEC.Semantics.LayerScheduleW
import FormalRV.QEC.Semantics.MixedAxisLoss
import FormalRV.QEC.Semantics.ProgramAdmission
import FormalRV.QEC.Semantics.SpaceColumn

-- Pauli-product measurement syntax and semantics backing the `.qppm` layer.

-- System-level scheduling and physical lowering backing the `.sysprog` layer.
import FormalRV.System.PhysicalLowering

-- Shor program adapters and the frozen-program semantics rails.
import FormalRV.Shor.Program.AuditManifest
import FormalRV.Shor.Program.CostSymDemo
import FormalRV.Shor.Program.CostSymTests
import FormalRV.Shor.Program.Gidney2025Phaseup
import FormalRV.Shor.Program.Gidney2025Residue
import FormalRV.Shor.Program.QCLA
import FormalRV.Shor.ProgramAdapters.EflatCongr
import FormalRV.Shor.ProgramAdapters.GE2021.CallFactorsLower
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.HadamardChannel
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.ReleaseDefect
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.SuperpositionLift
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCPTP
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordFragment
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircForRangeChannel
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircGround
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircHasCallFold
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircRunAtDenote
import FormalRV.Shor.ProgramAdapters.Semantics.Core.DenoteCongruence
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircUnitaryLine
import FormalRV.Shor.ProgramAdapters.SignedLoop
import FormalRV.Shor.ProgramAdapters.Workspace.Witness

-- Scalable witnesses for the number-theoretic and table clauses of a Shor `requires` block.
import FormalRV.Shor.Witness.Certificates
import FormalRV.Shor.Witness.Tables
import FormalRV.Shor.Witness.RSA2048

-- The inter-layer proof-obligation interface.
import FormalRV.Contract.Instances.CompilerIR

-- Code construction and ideal merge/split correctness for the OCaml compiler.
import FormalRV.Compile.Code.CanonicalProduct
import FormalRV.Compile.Code.CanonicalStabilizer
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Compile.SysPasses.All
import FormalRV.Compile.Validation.ValidationAudit
import FormalRV.Compile.Validation.ValidatedAdaptive
import FormalRV.Compile.Validation.ValidatedSequence
import FormalRV.Compile.Code.SignedPauliMatrix
import FormalRV.Compile.Execution.CheckedExecution
import FormalRV.Compile.FileCertificate.CanonicalDecodedArtifact
import FormalRV.Compile.FileCertificate.ArtifactCertification
import FormalRV.Compile.FileCertificate.DecodedPreparation
import FormalRV.Compile.Preparation.PreparationReadout
import FormalRV.Compile.Preparation.PreparationMass
import FormalRV.Compile.Preparation.PreparationPositivity
import FormalRV.Compile.Execution.GuardedExecutionSimulation
import FormalRV.Compile.Execution.DynamicPreparationMatch
import FormalRV.Compile.Execution.DynamicPreparationSimulation
import FormalRV.Compile.Execution.DynamicReplay
import FormalRV.Compile.Execution.DynamicAtomCoverage
import FormalRV.Compile.Execution.DynamicReplayProducer
import FormalRV.Compile.Execution.DynamicReplaySimulation
import FormalRV.Compile.Register.SignedDelivery
import FormalRV.Compile.Register.EncodedActiveReset
import FormalRV.Compile.Register.EncodedResourceReset
import FormalRV.Compile.Register.SignedResourceObservation
import FormalRV.Compile.Register.SignedCCZObservation
import FormalRV.Compile.Register.BlockObservation
import FormalRV.Compile.Register.LogicalSubsystem
import FormalRV.Compile.Register.SignedPlacedDelivery
import FormalRV.Compile.Execution.DynamicFileScope
import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Compile.Register.BlockRegister
import FormalRV.Compile.Register.BlockRegisterOperators
import FormalRV.Compile.Register.InventoryLogicalLayout
import FormalRV.Compile.Register.InventoryPhysicalLayout
import FormalRV.Compile.Register.InventoryRegister
import FormalRV.Compile.Register.AddressedTensorTransport
import FormalRV.Compile.Register.InventoryRegisterActions
import FormalRV.Compile.Register.PartialLogicalLayout
import FormalRV.Compile.Register.PartialLogicalObservation
import FormalRV.Compile.Register.CursorLogicalLayout
import FormalRV.Compile.Register.BlockRegisterChecks
import FormalRV.Compile.Register.InventoryRegisterChecks
import FormalRV.Compile.Register.LogicalSubsystemActions
import FormalRV.Compile.Code.EncodingCompletenessDensity
import FormalRV.Compile.Code.SparseEncodingCompleteness
import FormalRV.Compile.CodeBlock.ExactMatrixEncoder
import FormalRV.Compile.CodeBlock.ExactMatrixCompleteness
import FormalRV.Compile.CodeBlock.BlockEncoding
import FormalRV.Compile.CodeBlock.BlockEncodingFamily
import FormalRV.Compile.CodeBlock.BlockEncodingDimension
import FormalRV.Compile.Register.PlacedBlockEncoding
import FormalRV.Compile.CodeBlock.CertifiedCodeBlock
import FormalRV.Compile.Code.CodeRankSearch
import FormalRV.Compile.CodeBlock.CodeBlockProducer
import FormalRV.Compile.CodeBlock.LogicalEncoderSearch
import FormalRV.Compile.Code.PauliTrace
import FormalRV.Compile.Code.SignedCodespaceExistence
import FormalRV.Compile.Code.DeclaredLogicalMatrices
import FormalRV.Compile.CodeBlock.LogicalProjectorExistence
import FormalRV.Compile.CodeBlock.LogicalEncoderCandidate
import FormalRV.Compile.CodeBlock.LogicalEncoderOrbit
import FormalRV.Compile.CodeBlock.LogicalEncoderGram
import FormalRV.Compile.CodeBlock.CanonicalLogicalAction
import FormalRV.Compile.CodeBlock.LogicalEncoderActions
import FormalRV.Compile.CodeBlock.LogicalEncoderCoverage
import FormalRV.Compile.Code.PauliBinaryDual
import FormalRV.Compile.CodeBlock.CodeBasisDimension
import FormalRV.Compile.CodeBlock.EncoderCompletenessFromRank
import FormalRV.Compile.CodeBlock.LogicalEncoderComplete
import FormalRV.Compile.Register.LayoutSearch
import FormalRV.Compile.Validation.ReachableMergeSigns
import FormalRV.Compile.System.Protocol.MergedDeclarationRank
import FormalRV.Compile.System.Protocol.MergedDeclarationSemantics
import FormalRV.Compile.System.Protocol.CheckedMergedDeclaration
import FormalRV.Compile.Code.MergedRank
import FormalRV.QEC.LatticeSurgery.VerifiedMergedCode
import FormalRV.QEC.Semantics.CanonicalSurgery

-- Canonical Hoare rules and the source-specific proof-interface migration.
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds
import FormalRV.Compile.Register.CursorRegister
import FormalRV.Compile.Register.PartialLogicalActions
import FormalRV.Compile.Register.CursorRegisterActions
import FormalRV.Compile.Register.EmittedSignedDelivery
import FormalRV.Compile.Register.CursorSourceFactors
import FormalRV.Compile.Register.CursorSourceActions
import FormalRV.Compile.Register.CursorObservationFamily
import FormalRV.Compile.Register.CursorOrdinarySemantics
import FormalRV.Compile.Register.CursorOrdinaryReplay
import FormalRV.Compile.Register.CursorPreparationIsolation
import FormalRV.Compile.Register.CursorFreshness
import FormalRV.Compile.Register.BlockFamilyPermutation
import FormalRV.Compile.Register.EncodedBlockReset
import FormalRV.Compile.Register.InventoryResourceSelection
import FormalRV.Compile.Register.ResourceRebinding
import FormalRV.Compile.Register.InventoryBlockChart
import FormalRV.Compile.Register.InventoryResourceChart
import FormalRV.Compile.Register.InventoryResourceBits
import FormalRV.Compile.Register.InventoryResourceReset
import FormalRV.Compile.Register.SignedResourceChart
import FormalRV.Compile.Register.InventorySignedDelivery
import FormalRV.Compile.Register.PartialLogicalReduction
import FormalRV.Compile.Register.CursorDeliveryReduction
import FormalRV.Compile.Register.PartialLogicalShadow
import FormalRV.Compile.Register.LogicalSubsystemComplement
import FormalRV.Compile.Register.LogicalSubsystemObservation
import FormalRV.Compile.Register.LogicalSubsystemReset
import FormalRV.Compile.Register.DisjointLogicalSelection
import FormalRV.Compile.Register.CursorResourceSelection
import FormalRV.Compile.Register.PartialLogicalRebind
import FormalRV.Compile.Register.CursorRebinding
import FormalRV.Compile.FileCertificate.CursorReachability
import FormalRV.Compile.Preparation.MagicStatePermutation
import FormalRV.Compile.Register.SignedResourceOrder
import FormalRV.Compile.Register.SpectatorReset
import FormalRV.Compile.Register.CursorShadowDelivery
import FormalRV.Compile.Register.WireObservationChart
import FormalRV.Compile.Register.PartialLogicalObservationChart
import FormalRV.Compile.Register.DisjointLogicalChart
import FormalRV.Compile.Register.CursorResourceObservation
import FormalRV.Compile.Register.DisjointRebindingQuantum
import FormalRV.Compile.Register.InventoryLogicalResourceChart
import FormalRV.Compile.Register.InventoryServiceReset
import FormalRV.Compile.Register.InventoryDeliveryModel
import FormalRV.Compile.Register.CursorPreparationQuantum
import FormalRV.Compile.Register.CursorPreparationReplay
import FormalRV.Compile.FileCertificate.CursorReplayLocals
import FormalRV.Compile.FileCertificate.CursorReplayProbability
import FormalRV.Compile.FileCertificate.CursorFileExecution
import FormalRV.Compile.FileCertificate.InventoryExecutionProperties
import FormalRV.Compile.Register.PartialLogicalInput
import FormalRV.Compile.Register.CursorDeclaredInput
import FormalRV.Compile.FileCertificate.DynamicFileQuantum
import FormalRV.Compile.FileCertificate.DynamicFileProbability
import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.Injection.ExternalInjectionBranches
import FormalRV.Compile.Injection.NamedInjectionPreparation
import FormalRV.Compile.Injection.CanonicalPaddedOperator
import FormalRV.Compile.Register.WireObservationOperators
import FormalRV.Compile.Injection.CanonicalInjectionAxes
import FormalRV.Compile.Injection.CanonicalInjectionReset
import FormalRV.Compile.Injection.CanonicalInjectionRelations
import FormalRV.Compile.Injection.ExternalQuarterExecution
import FormalRV.Compile.Injection.CanonicalQuarterExecution
import FormalRV.Compile.Injection.CanonicalQuarterChannel
import FormalRV.Compile.Injection.CanonicalQuarterCorrect
import FormalRV.Compile.Preparation.PreparedHelperTrace
import FormalRV.Compile.Injection.CanonicalHelperDiscard
import FormalRV.Compile.Injection.CanonicalQuarterDiscard
import FormalRV.Compile.Injection.CanonicalTResetChannel
import FormalRV.Compile.Injection.CanonicalTComposition
import FormalRV.Compile.Injection.DisjointHelperObservation
import FormalRV.Compile.Injection.CanonicalDataDiscard
import FormalRV.Compile.Injection.SelectedDataAction
import FormalRV.Compile.Injection.SelectedQuarterInstrument
import FormalRV.Compile.Injection.SelectedTChannel
import FormalRV.Compile.Injection.CanonicalCompatibleAxes
import FormalRV.Compile.Injection.InjectionRecordInstrument
import FormalRV.Compile.Injection.SelectedTCorrectness
import FormalRV.Compile.Injection.CertifiedInjectionInstrument
import FormalRV.Compile.Register.DisjointRebindingChart
import FormalRV.Compile.Register.CursorRebindingChart
import FormalRV.Compile.Register.CanonicalPreparationChart
import FormalRV.Compile.Register.SignedResourcePortChart
import FormalRV.Compile.Register.PartialLogicalSwap
import FormalRV.Compile.Register.PartialLogicalSwapBits
import FormalRV.Compile.Register.PartialLogicalIndexBits
import FormalRV.Compile.Register.PartialLogicalCross
import FormalRV.Compile.Register.PartialLogicalShadowObservation
import FormalRV.Compile.Code.RotationPrimitive
import FormalRV.Compile.Injection.RotationMatching
import FormalRV.Compile.Injection.CanonicalRotation
import FormalRV.Compile.Injection.CertifiedRotationInstrument
import FormalRV.Compile.Injection.SelectedRotationInstrument

import FormalRV.QParamQEC.TableMax
import FormalRV.Compile.Index.IndexScope
import FormalRV.Compile.Source.SourceFuel
import FormalRV.Compile.Target.TargetFuel
import FormalRV.Compile.FileCertificate.CertifiedFuel
import FormalRV.Compile.Lowering.Resources.ResourcePitch
import FormalRV.Compile.Validation.BandRelocation
import FormalRV.Compile.Execution.ParametricReplay
import FormalRV.Compile.Execution.ParametricExpansion
import FormalRV.Compile.Lowering.Resources.TableMaxReadControls
import FormalRV.Compile.Validation.FrameComposition
import FormalRV.Compile.Lowering.Resources.ResourceComposition
import FormalRV.Compile.Execution.ParametricControlFlow
import FormalRV.QParamQEC.TableMaxFileControls


import FormalRV.Compile.Lowering.Resources.SymbolicBoundControls
import FormalRV.Compile.FileCertificate.ParametricFileCoverage

import FormalRV.Compile.Lowering.Resources.AffinePlacement
import FormalRV.Compile.Lowering.Walk.CompilerContext
import FormalRV.Compile.Lowering.Walk.LoopEntry
import FormalRV.Compile.Lowering.Calls.CallReturnContext
import FormalRV.Compile.FileCertificate.TraversalCoverage
import FormalRV.Compile.Source.SourceLeafBounds
import FormalRV.Compile.FileCertificate.PhysicalFileCoverage
import FormalRV.Compile.Target.TargetContinuation
import FormalRV.Compile.FileCertificate.ConstructedQuantumCoverage
import FormalRV.Compile.NativePlan.NativePlanArtifact
import FormalRV.Compile.Artifact.ArtifactSourceText
import FormalRV.Compile.Index.MachineResourceProduct
import FormalRV.Compile.Lowering.Scoped.ScopedRecursiveRecordSummary
import FormalRV.Compile.Lowering.Scoped.ScopedProgramRecords
import FormalRV.Compile.NativePlan.NativeFamilyArtifact
-- The .qppm -> .qec pass chain, proved and validated (docs/design/QPPM_TO_QEC_PASSES.md).
import FormalRV.Compile.Passes.Desugar
import FormalRV.Compile.Passes.Select
import FormalRV.Compile.Passes.SelectSound
import FormalRV.Compile.Passes.ReadoutPass
import FormalRV.Compile.Passes.QecSemantics
import FormalRV.Compile.Passes.QecMixture
import FormalRV.Compile.Passes.SurgeryTemplate
import FormalRV.Compile.Passes.LayoutRules
import FormalRV.Compile.Passes.FusePass
import FormalRV.Compile.Passes.FusePassSound
import FormalRV.Compile.Passes.FrontPasses
import FormalRV.Compile.Passes.CodeModel
import FormalRV.Compile.Passes.WireView
import FormalRV.Compile.Passes.LayoutSim
import FormalRV.Compile.Passes.LayoutKernels
import FormalRV.Compile.Passes.CallScope
import FormalRV.Compile.Passes.FusionAlgebra
import FormalRV.Compile.Passes.HadamardGadget
import FormalRV.Compile.Passes.HadamardDensity
import FormalRV.Compile.Passes.FuseSource
import FormalRV.Compile.Passes.FuseSteps
import FormalRV.Compile.Passes.LayoutSound
import FormalRV.Compile.Passes.KernelEq
import FormalRV.Compile.Passes.LayoutConv
import FormalRV.Compile.Passes.LayoutPitch
import FormalRV.Compile.Passes.CczAlgebra
import FormalRV.Compile.Passes.CczKind
import FormalRV.Compile.Passes.CczTarget
import FormalRV.Compile.Passes.CczChain
import FormalRV.Compile.Passes.FuseWeights
import FormalRV.Compile.Passes.CczSource
import FormalRV.Compile.Passes.CczPair
import FormalRV.Compile.Passes.CczSound
import FormalRV.Compile.Passes.ToffoliAlgebra
import FormalRV.Compile.Passes.ToffoliSource
import FormalRV.Compile.Passes.ToffoliSound
import FormalRV.Compile.Passes.LayoutMain
import FormalRV.Compile.Passes.LayoutCall
import FormalRV.Compile.Passes.LayoutDerive
import FormalRV.Compile.Passes.EndToEnd
import FormalRV.Compile.Passes.Hygiene
import FormalRV.Compile.Passes.Allocation
import FormalRV.Compile.Passes.AllocationSound
import FormalRV.Compile.Passes.Validate
import FormalRV.Compile.Passes.ValidateRenamed
import FormalRV.Compile.Passes.EncodingInstance
import FormalRV.Compile.Passes.Certify
import FormalRV.Compile.Passes.Resolved
import FormalRV.Compile.Passes.Allocated
import FormalRV.Compile.Passes.LayoutBridge
import FormalRV.Compile.Passes.LayoutSplit
import FormalRV.Compile.Passes.LayoutSplitValidate
import FormalRV.Compile.Passes.ReadoutTemplate
import FormalRV.Compile.Passes.CertifyDistinct
import FormalRV.Compile.Passes.AllocatedM
import FormalRV.Compile.Passes.AllocationSoundM
import FormalRV.Compile.Passes.CallScopeM
import FormalRV.Compile.Passes.CczChainM
import FormalRV.Compile.Passes.CczSoundM
import FormalRV.Compile.Passes.CczTargetM
import FormalRV.Compile.Passes.CertifyDistinctM
import FormalRV.Compile.Passes.CertifyDistinctMulti
import FormalRV.Compile.Passes.CertifyDistinctSeg
import FormalRV.Compile.Passes.CertifyM
import FormalRV.Compile.Passes.EncodingInstanceM
import FormalRV.Compile.Passes.EncodingInstancePadM
import FormalRV.Compile.Passes.EndToEndM
import FormalRV.Compile.Passes.EndToEndMulti
import FormalRV.Compile.Passes.EndToEndMultiPad
import FormalRV.Compile.Passes.EndToEndPassesM
import FormalRV.Compile.Passes.EndToEndValidateM
import FormalRV.Compile.Passes.FamilyTable
import FormalRV.Compile.Passes.FusePassSoundL
import FormalRV.Compile.Passes.FusionL
import FormalRV.Compile.Passes.LayoutBridgeM
import FormalRV.Compile.Passes.LayoutCallM
import FormalRV.Compile.Passes.LayoutCallS
import FormalRV.Compile.Passes.LayoutDeriveM
import FormalRV.Compile.Passes.LayoutMainM
import FormalRV.Compile.Passes.LayoutRulesM
import FormalRV.Compile.Passes.LayoutSimM
import FormalRV.Compile.Passes.LayoutSoundFusedBM
import FormalRV.Compile.Passes.LayoutSoundFusedM
import FormalRV.Compile.Passes.LayoutSoundHadM
import FormalRV.Compile.Passes.LayoutSoundM
import FormalRV.Compile.Passes.LayoutSoundPairM
import FormalRV.Compile.Passes.LayoutSplitM
import FormalRV.Compile.Passes.LayoutSplitValidateM
import FormalRV.Compile.Passes.PadK
import FormalRV.Compile.Passes.ReadoutPassL
import FormalRV.Compile.Passes.RegisterCat
import FormalRV.Compile.Passes.RegisterSegs
import FormalRV.Compile.Passes.RegisterSegsPad
import FormalRV.Compile.Passes.ResolvedM
import FormalRV.Compile.Passes.SelectLayout
import FormalRV.Compile.Passes.SelectLayoutBridge
import FormalRV.Compile.Passes.SelectLayoutGlobal
import FormalRV.Compile.Passes.SingleFamily
import FormalRV.Compile.Passes.SingleFamilyFull
import FormalRV.Compile.Passes.SingleFamilyLibrary
import FormalRV.Compile.Passes.SingleFamilyValidate
import FormalRV.Compile.Passes.ToffoliBridge
import FormalRV.Compile.Passes.ToffoliSoundM
import FormalRV.Compile.Passes.ValidateLedgerM
import FormalRV.Compile.Passes.ValidateM
import FormalRV.Compile.Passes.ValidateRenamedM
import FormalRV.Compile.Passes.ClonePass
import FormalRV.Compile.Passes.MoveSound
import FormalRV.Compile.Passes.StreamZ
import FormalRV.Compile.Passes.FanGuard
import FormalRV.Compile.Passes.Locality
import FormalRV.Compile.Passes.MagicDelivery
import FormalRV.Compile.Passes.FanObligation
import FormalRV.Compile.Passes.ExtractBlocks
import FormalRV.Compile.Passes.FuseFan
import FormalRV.Compile.Passes.LayoutSoundFanM
import FormalRV.Resource.Runtime.LongestPath
import FormalRV.Resource.Runtime.Regressions
import FormalRV.Resource.Runtime.WrittenSpec

import FormalRV.Shor.JonesToffoli
