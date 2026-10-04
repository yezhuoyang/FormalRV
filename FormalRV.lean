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
import FormalRV.QParamSpecPPM.Census
import FormalRV.QParamSpecPPM.CliffordBranches
import FormalRV.QParamSpecPPM.Pins
import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamSpecPPM.SynthError
import FormalRV.QParamSpecPPM.TraceNormSurface
import FormalRV.QParamSpecPPM.NoiseSurface
import FormalRV.QParamSpecPPM.ApproximateObligation
import FormalRV.QParamSpecPPM.CertifiedObligation
import FormalRV.QParamSpecPPM.FlushCertificate
import FormalRV.QParamSpecPPM.AllocatorStructure
import FormalRV.QParamSpecPPM.PendingCertifiedSpec
import FormalRV.QParamSpecPPM.CheckedCompilation
import FormalRV.QParamSpecPPM.SemanticCompilationWithRecords
import FormalRV.QParamSpecPPM.ApproximateSourceCompilation
import FormalRV.QParamSpecPPM.ProbabilityBudgetExpression
import FormalRV.QParamSpecPPM.OutcomeErrorEmission
import FormalRV.QParamSpecPPM.HCompilerCertificate
import FormalRV.QParamSpecPPM.GateDictionary
import FormalRV.QParamSpecPPM.BuiltinRotationCapsules
import FormalRV.QParamSpecPPM.GenericFrameCapsule
import FormalRV.QParamSpecPPM.GenericQuarterCapsule
import FormalRV.QParamSpecPPM.GenericTCapsule
import FormalRV.QParamSpecPPM.TFrameClosure
import FormalRV.QParamSpecPPM.MeasurementCapsule
import FormalRV.QParamSpecPPM.ConditionalCapsule
import FormalRV.QParamSpecPPM.ConditionalFrameClosure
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
import FormalRV.QParamSpecSys.BoundsProofs
import FormalRV.QParamSpecSys.ControlTests
import FormalRV.QParamSpecSys.OccupancyProofs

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
import FormalRV.QEC.Parametric.PhysProgCorrect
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
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.HoareDensity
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
import FormalRV.Compile.CanonicalProduct
import FormalRV.Compile.CanonicalStabilizer
import FormalRV.Compile.CodeInterpretation
import FormalRV.Compile.SysPasses.All
import FormalRV.Compile.ValidationAudit
import FormalRV.Compile.ValidatedAdaptive
import FormalRV.Compile.ValidatedSequence
import FormalRV.Compile.SignedPauliMatrix
import FormalRV.Compile.CheckedExecution
import FormalRV.Compile.CanonicalDecodedArtifact
import FormalRV.Compile.ArtifactCertification
import FormalRV.Compile.DecodedPreparation
import FormalRV.Compile.PreparationReadout
import FormalRV.Compile.PreparationMass
import FormalRV.Compile.PreparationPositivity
import FormalRV.Compile.GuardedExecutionSimulation
import FormalRV.Compile.DynamicPreparationMatch
import FormalRV.Compile.DynamicPreparationSimulation
import FormalRV.Compile.DynamicReplay
import FormalRV.Compile.DynamicAtomCoverage
import FormalRV.Compile.DynamicReplayProducer
import FormalRV.Compile.DynamicReplaySimulation
import FormalRV.Compile.SignedDelivery
import FormalRV.Compile.EncodedActiveReset
import FormalRV.Compile.EncodedResourceReset
import FormalRV.Compile.SignedResourceObservation
import FormalRV.Compile.SignedCCZObservation
import FormalRV.Compile.BlockObservation
import FormalRV.Compile.LogicalSubsystem
import FormalRV.Compile.SignedPlacedDelivery
import FormalRV.Compile.DynamicFileScope
import FormalRV.Compile.DynamicFileStructure
import FormalRV.Compile.BlockRegister
import FormalRV.Compile.BlockRegisterOperators
import FormalRV.Compile.InventoryLogicalLayout
import FormalRV.Compile.InventoryPhysicalLayout
import FormalRV.Compile.InventoryRegister
import FormalRV.Compile.AddressedTensorTransport
import FormalRV.Compile.InventoryRegisterActions
import FormalRV.Compile.PartialLogicalLayout
import FormalRV.Compile.PartialLogicalObservation
import FormalRV.Compile.CursorLogicalLayout
import FormalRV.Compile.BlockRegisterChecks
import FormalRV.Compile.InventoryRegisterChecks
import FormalRV.Compile.LogicalSubsystemActions
import FormalRV.Compile.EncodingCompletenessDensity
import FormalRV.Compile.SparseEncodingCompleteness
import FormalRV.Compile.ExactMatrixEncoder
import FormalRV.Compile.ExactMatrixCompleteness
import FormalRV.Compile.BlockEncoding
import FormalRV.Compile.BlockEncodingFamily
import FormalRV.Compile.BlockEncodingDimension
import FormalRV.Compile.PlacedBlockEncoding
import FormalRV.Compile.CertifiedCodeBlock
import FormalRV.Compile.CodeRankSearch
import FormalRV.Compile.CodeBlockProducer
import FormalRV.Compile.LogicalEncoderSearch
import FormalRV.Compile.PauliTrace
import FormalRV.Compile.SignedCodespaceExistence
import FormalRV.Compile.DeclaredLogicalMatrices
import FormalRV.Compile.LogicalProjectorExistence
import FormalRV.Compile.LogicalEncoderCandidate
import FormalRV.Compile.LogicalEncoderOrbit
import FormalRV.Compile.LogicalEncoderGram
import FormalRV.Compile.CanonicalLogicalAction
import FormalRV.Compile.LogicalEncoderActions
import FormalRV.Compile.LogicalEncoderCoverage
import FormalRV.Compile.PauliBinaryDual
import FormalRV.Compile.CodeBasisDimension
import FormalRV.Compile.EncoderCompletenessFromRank
import FormalRV.Compile.LogicalEncoderComplete
import FormalRV.Compile.LayoutSearch
import FormalRV.Compile.ReachableMergeSigns
import FormalRV.Compile.MergedDeclarationRank
import FormalRV.Compile.MergedDeclarationSemantics
import FormalRV.Compile.CheckedMergedDeclaration
import FormalRV.Compile.MergedRank
import FormalRV.QEC.LatticeSurgery.VerifiedMergedCode
import FormalRV.QEC.Semantics.CanonicalSurgery

-- Canonical Hoare rules and the source-specific proof-interface migration.
import FormalRV.QParamSpecSys.ProgramResourceBounds
import FormalRV.Compile.CursorRegister
import FormalRV.Compile.PartialLogicalActions
import FormalRV.Compile.CursorRegisterActions
import FormalRV.Compile.EmittedSignedDelivery
import FormalRV.Compile.CursorSourceFactors
import FormalRV.Compile.CursorSourceActions
import FormalRV.Compile.CursorObservationFamily
import FormalRV.Compile.CursorOrdinarySemantics
import FormalRV.Compile.CursorOrdinaryReplay
import FormalRV.Compile.CursorPreparationIsolation
import FormalRV.Compile.CursorFreshness
import FormalRV.Compile.BlockFamilyPermutation
import FormalRV.Compile.EncodedBlockReset
import FormalRV.Compile.InventoryResourceSelection
import FormalRV.Compile.ResourceRebinding
import FormalRV.Compile.InventoryBlockChart
import FormalRV.Compile.InventoryResourceChart
import FormalRV.Compile.InventoryResourceBits
import FormalRV.Compile.InventoryResourceReset
import FormalRV.Compile.SignedResourceChart
import FormalRV.Compile.InventorySignedDelivery
import FormalRV.Compile.PartialLogicalReduction
import FormalRV.Compile.CursorDeliveryReduction
import FormalRV.Compile.PartialLogicalShadow
import FormalRV.Compile.LogicalSubsystemComplement
import FormalRV.Compile.LogicalSubsystemObservation
import FormalRV.Compile.LogicalSubsystemReset
import FormalRV.Compile.DisjointLogicalSelection
import FormalRV.Compile.CursorResourceSelection
import FormalRV.Compile.PartialLogicalRebind
import FormalRV.Compile.CursorRebinding
import FormalRV.Compile.CursorReachability
import FormalRV.Compile.MagicStatePermutation
import FormalRV.Compile.SignedResourceOrder
import FormalRV.Compile.SpectatorReset
import FormalRV.Compile.CursorShadowDelivery
import FormalRV.Compile.WireObservationChart
import FormalRV.Compile.PartialLogicalObservationChart
import FormalRV.Compile.DisjointLogicalChart
import FormalRV.Compile.CursorResourceObservation
import FormalRV.Compile.DisjointRebindingQuantum
import FormalRV.Compile.InventoryLogicalResourceChart
import FormalRV.Compile.InventoryServiceReset
import FormalRV.Compile.InventoryDeliveryModel
import FormalRV.Compile.CursorPreparationQuantum
import FormalRV.Compile.CursorPreparationReplay
import FormalRV.Compile.CursorReplayLocals
import FormalRV.Compile.CursorReplayProbability
import FormalRV.Compile.CursorFileExecution
import FormalRV.Compile.InventoryExecutionProperties
import FormalRV.Compile.PartialLogicalInput
import FormalRV.Compile.CursorDeclaredInput
import FormalRV.Compile.DynamicFileQuantum
import FormalRV.Compile.DynamicFileProbability
import FormalRV.Compile.DynamicFileCoverage
import FormalRV.Compile.ExternalInjectionBranches
import FormalRV.Compile.NamedInjectionPreparation
import FormalRV.Compile.CanonicalPaddedOperator
import FormalRV.Compile.WireObservationOperators
import FormalRV.Compile.CanonicalInjectionAxes
import FormalRV.Compile.CanonicalInjectionReset
import FormalRV.Compile.CanonicalInjectionRelations
import FormalRV.Compile.ExternalQuarterExecution
import FormalRV.Compile.CanonicalQuarterExecution
import FormalRV.Compile.CanonicalQuarterChannel
import FormalRV.Compile.CanonicalQuarterCorrect
import FormalRV.Compile.PreparedHelperTrace
import FormalRV.Compile.CanonicalHelperDiscard
import FormalRV.Compile.CanonicalQuarterDiscard
import FormalRV.Compile.CanonicalTResetChannel
import FormalRV.Compile.CanonicalTComposition
import FormalRV.Compile.DisjointHelperObservation
import FormalRV.Compile.CanonicalDataDiscard
import FormalRV.Compile.SelectedDataAction
import FormalRV.Compile.SelectedQuarterInstrument
import FormalRV.Compile.SelectedTChannel
import FormalRV.Compile.CanonicalCompatibleAxes
import FormalRV.Compile.InjectionRecordInstrument
import FormalRV.Compile.SelectedTCorrectness
import FormalRV.Compile.CertifiedInjectionInstrument
import FormalRV.Compile.DisjointRebindingChart
import FormalRV.Compile.CursorRebindingChart
import FormalRV.Compile.CanonicalPreparationChart
import FormalRV.Compile.SignedResourcePortChart
import FormalRV.Compile.PartialLogicalSwap
import FormalRV.Compile.PartialLogicalSwapBits
import FormalRV.Compile.PartialLogicalIndexBits
import FormalRV.Compile.PartialLogicalCross
import FormalRV.Compile.PartialLogicalShadowObservation
import FormalRV.Compile.RotationPrimitive
import FormalRV.Compile.RotationMatching
import FormalRV.Compile.CanonicalRotation
import FormalRV.Compile.CertifiedRotationInstrument
import FormalRV.Compile.SelectedRotationInstrument

import FormalRV.QParamQEC.TableMax
import FormalRV.Compile.IndexScope
import FormalRV.Compile.SourceFuel
import FormalRV.Compile.TargetFuel
import FormalRV.Compile.CertifiedFuel
import FormalRV.Compile.ResourcePitch
import FormalRV.Compile.BandRelocation
import FormalRV.Compile.ParametricReplay
import FormalRV.Compile.ParametricExpansion
import FormalRV.Compile.TableMaxReadControls
import FormalRV.Compile.FrameComposition
import FormalRV.Compile.ResourceComposition
import FormalRV.Compile.ParametricControlFlow
import FormalRV.QParamQEC.TableMaxFileControls


import FormalRV.Compile.SymbolicBoundControls
import FormalRV.Compile.ParametricFileCoverage

import FormalRV.Compile.AffinePlacement
import FormalRV.Compile.CompilerContext
import FormalRV.Compile.LoopEntry
import FormalRV.Compile.CallReturnContext
import FormalRV.Compile.TraversalCoverage
import FormalRV.Compile.SourceLeafBounds
import FormalRV.Compile.PhysicalFileCoverage
import FormalRV.Compile.TargetContinuation
import FormalRV.Compile.ConstructedQuantumCoverage
import FormalRV.Compile.NativePlanArtifact
import FormalRV.Compile.ArtifactSourceText
import FormalRV.Compile.MachineResourceProduct
import FormalRV.Compile.ScopedRecursiveRecordSummary
import FormalRV.Compile.ScopedProgramRecords
import FormalRV.Compile.NativeFamilyArtifact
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
