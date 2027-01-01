-- Default build target (core): the language stack, the compiler proofs, Shor, Arithmetic and QEC.
-- Examples and the paper audits are separate targets under FormalRV/Targets/ (target split of 2026-10-03):
--   lake build FormalRV.Targets.All         everything (what `lake build` built before the split)
--   lake build FormalRV.Targets.Examples    regression examples and compiler fixtures
--   lake build FormalRV.Targets.<Paper>     Gidney2025, GidneyEkera2021, CainXu2026, Textbook, AuditShared
-- Add an import here only for a general (non-example, non-paper) module; add example and audit modules to
-- the matching FormalRV/Targets/*.lean file. See docs/codemap/README.md.
/-
  FormalRV -- formally-verified resource estimation for fault-tolerant Shor.

  The library is one parametric language, carried across four layers, each with its
  own specification language:

      QParam  ->  QParamPPM  ->  QParamQEC  ->  QParamSys
      .prog       .qppm          .qec           .sysprog

  A program is text on disk.  Lean parses it; nothing here defines a program or a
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
import FormalRV.QParamPPM.Quarter.QuarterRotPin
import FormalRV.Descent.CallInv

-- The specification language at the `.qppm` layer.
import FormalRV.QParamSpecPPM.Pins.Pins
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpecPPM.Surface.SynthError
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpecPPM.Surface.NoiseSurface
import FormalRV.QParamSpecPPM.Semantics.ApproximateObligation
import FormalRV.QParamSpecPPM.Semantics.ApproximateSource
import FormalRV.QParamSpecPPM.Certificates.FlushCertificate
import FormalRV.QParamSpecPPM.Allocator.AllocatorStructure
import FormalRV.QParamSpecPPM.Certificates.PendingCertifiedSpec
import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation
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
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxCapsule
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxIdeal
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxFacts
import FormalRV.QParamPPM.CczTeleport.Fresh
import FormalRV.QParamPPM.CczTeleport.Auto.AutoAlgebra
import FormalRV.QParamPPM.CczTeleport.Auto.AutoSteps
import FormalRV.QParamPPM.CczTeleport.Auto.AutoPrep
import FormalRV.QParamPPM.CczTeleport.Auto.AutoChannel
import FormalRV.QParamPPM.CczTeleport.Auto.AutoKraus
import FormalRV.QParamPPM.CczTeleport.Auto.AutoBody
import FormalRV.QParamPPM.CczTeleport.Auto.AutoCapsule
import FormalRV.QParamPPM.CczTeleport.Auto.AutoJunk
import FormalRV.QParamPPM.CczTeleport.Auto.AutoCcx
import FormalRV.QParamPPM.CczTeleport.Auto.AutoCcxCapsule
import FormalRV.QParamPPM.CczTeleport.And.AndInvis
import FormalRV.QParamPPM.CczTeleport.And.AndBlock
import FormalRV.QParamPPM.CczTeleport.And.AndJunk
import FormalRV.QParamPPM.CczTeleport.Auto.AutoInvis
import FormalRV.QParamPPM.CczTeleport.Auto.AutoCcxFacts
import FormalRV.QParamSpecPPM.Capsules.TFrameClosure
import FormalRV.QParamSpecPPM.Capsules.MeasurementCapsule
import FormalRV.QParamSpecPPM.Capsules.ConditionalCapsule
import FormalRV.QParamSpecPPM.Capsules.ConditionalFrameClosure
import FormalRV.QParamPPM.T.TRecordAllocation

-- L3 `.qec`: the logical QEC program, parser + renderer + lowering.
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
import FormalRV.Descent.Passes.CczLeaf.AndText
import FormalRV.Descent.Passes.CczLeaf.AndAlloc
import FormalRV.Descent.Passes.CczLeaf.AndChannel
import FormalRV.Descent.Passes.CczLeaf.AndSound
import FormalRV.Descent.Passes.CczLeaf.Mixed
import FormalRV.Descent.Passes.CczLeaf.Blocks
import FormalRV.Descent.Passes.CczLeaf.Level
import FormalRV.Descent.Passes.CczLeaf.Call
import FormalRV.Descent.Passes.CczLeaf.Program
import FormalRV.Descent.Passes.CczLeaf.LocW
import FormalRV.Descent.Passes.CczLeaf.LocLevel
import FormalRV.Descent.Passes.CczLeaf.CliffordT
import FormalRV.Descent.Passes.CczLeaf.AndRef
import FormalRV.Descent.Passes.CczLeaf.AndRun
import FormalRV.Descent.Passes.CczLeaf.AndEndpoint
import FormalRV.Descent.Passes.CczLeaf.AndElim
import FormalRV.Descent.Passes.CczLeaf.AndClean
import FormalRV.Descent.Passes.CczLeaf.Counts
import FormalRV.Descent.Passes.Semantics
import FormalRV.Descent.Passes.ScopedLeaf
import FormalRV.Descent.Passes.Regroup
import FormalRV.Descent.Passes.Ground.Ground
import FormalRV.Descent.Passes.Ground.GroundScope
import FormalRV.Descent.Passes.Ground.GroundSource
import FormalRV.Descent.Passes.Ground.GroundPacket
import FormalRV.Descent.Passes.Ground.GroundLeaf
import FormalRV.Descent.Passes.Ground.GroundItems
import FormalRV.Descent.Passes.Ground.GroundSound
import FormalRV.Descent.Passes.Ground.GroundPrint
import FormalRV.Descent.Passes.Ground.GroundEndpoint
import FormalRV.Descent.Passes.SourceSubst
import FormalRV.Descent.Passes.Ground.GroundCall
import FormalRV.Descent.Passes.Ground.GroundProgram
import FormalRV.Descent.Passes.Observable.ObsError
import FormalRV.Descent.Passes.Observable.ObsBasic
import FormalRV.Descent.Passes.Observable.ObsCapsule
import FormalRV.Descent.Passes.Observable.ObsLeaves
import FormalRV.Descent.Passes.Ground.GroundBudget
import FormalRV.Descent.Passes.Ground.GroundSynth
import FormalRV.Descent.Passes.SynthWitness
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.Descent.Passes.SpecTransport
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.PauliQuat
import FormalRV.Descent.Passes.ExactQuat
import FormalRV.Descent.Passes.RotBlock
import FormalRV.Descent.Passes.CliffordT.CliffordTCerts
import FormalRV.Descent.Passes.CliffordT.CliffordTChecks1
import FormalRV.Descent.Passes.CliffordT.CliffordTChecks2
import FormalRV.Descent.Passes.CliffordT.CliffordTChecks3
import FormalRV.Descent.Passes.CliffordT.CliffordTPolicy
import FormalRV.Descent.Passes.CliffordT.CliffordTSpec
import FormalRV.Descent.Passes.Budget.BudgetCount
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.Admit.AdmitContract
import FormalRV.Descent.Passes.TraceNorm
import FormalRV.Descent.Passes.TraceNormSpec
import FormalRV.Descent.Passes.Budget.RequestCount
import FormalRV.Descent.Passes.Budget.RequestBudget
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import FormalRV.Descent.Passes.Noise.LogicalNoise
import FormalRV.Descent.Passes.Noise.LocationNoise
import FormalRV.Descent.Passes.FrameConjugation
import FormalRV.Descent.Passes.Noise.NoisySpec
import FormalRV.Descent.Passes.Noise.NoiseCount
import FormalRV.Descent.Passes.CliffordT.CliffordTNoise
import FormalRV.Descent.Passes.Noise.NoiseRender
import FormalRV.Descent.Passes.Noise.NoisyCongr
import FormalRV.Descent.Passes.Noise.NoisyPrinted
import FormalRV.Descent.Passes.Budget.WindowBudget
import FormalRV.Descent.Passes.Ground.GroundMixed
import FormalRV.Descent.Passes.Noise.LocatedNoise
import FormalRV.Descent.Passes.Noise.LocatedIdeal
import FormalRV.Descent.Passes.Noise.LocatedAdmit
import FormalRV.Descent.Passes.Noise.StochasticValue
import FormalRV.Descent.Passes.Noise.IdleCadence
import FormalRV.Descent.Passes.SpecText
import FormalRV.Descent.Passes.DefCongrExt
import FormalRV.Descent.Passes.GadgetRow
import FormalRV.Descent.Passes.GadgetRowGiven
import FormalRV.Descent.Passes.LibRows
import FormalRV.Descent.Passes.LibRowsRead
import FormalRV.Descent.Passes.P2b.P2b
import FormalRV.Descent.Passes.P2b.P2bSlots
import FormalRV.Descent.Passes.P2b.P2bEndpoint
import FormalRV.Descent.Passes.P2bContract.Check

-- QEC codes, kernel and semantics backing the `.qec` layer.
import FormalRV.QEC.Codes.LiftedProduct.LPCheckCount

-- Pauli-product measurement syntax and semantics backing the `.qppm` layer.

-- System-level syntax and schedules backing the `.sysprog` layer.
import FormalRV.System.Schedule
import FormalRV.System.SysProg

-- Shor program adapters and the frozen-program semantics rails.
import FormalRV.Shor.Program.AuditManifest
import FormalRV.Shor.Program.Gidney2025Residue
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCPTP

-- From the order that a run of order finding gives to a factor.
import FormalRV.Shor.OrderFinding.Factor

-- Scalable witnesses for the number-theoretic and table clauses of a Shor `requires` block.
import FormalRV.Shor.Witness.Certificates
import FormalRV.Shor.Witness.Tables
import FormalRV.Shor.Witness.RSA2048

-- The inter-layer proof-obligation interface.

-- Code construction and ideal merge/split correctness for the OCaml compiler.
import FormalRV.Compile.Code.CanonicalProduct
import FormalRV.Compile.Code.CanonicalStabilizer
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Compile.SysPasses.All
import FormalRV.Compile.Lowering.Loops.DeclarationCeiling
import FormalRV.Compile.System.Physical.EncoderCodeContract
import FormalRV.Compile.Validation.ValidatedAdaptive
import FormalRV.Compile.Validation.ValidatedSequence
import FormalRV.Compile.Code.SignedPauliMatrix
import FormalRV.Compile.Execution.CheckedExecution
import FormalRV.Compile.FileCertificate.CanonicalDecodedArtifact
import FormalRV.Compile.FileCertificate.ArtifactCertification
import FormalRV.Compile.Preparation.PreparationMass
import FormalRV.Compile.Preparation.PreparationPositivity
import FormalRV.Compile.Execution.Guarded.GuardedExecutionSimulation
import FormalRV.Compile.Execution.Dynamic.DynamicPreparationMatch
import FormalRV.Compile.Execution.Dynamic.DynamicPreparationSimulation
import FormalRV.Compile.Execution.Dynamic.DynamicReplay
import FormalRV.Compile.Execution.Dynamic.DynamicAtomCoverage
import FormalRV.Compile.Execution.Dynamic.DynamicReplayProducer
import FormalRV.Compile.Execution.Dynamic.DynamicReplaySimulation
import FormalRV.Compile.Register.Signed.SignedDelivery
import FormalRV.Compile.Register.Encoded.EncodedActiveReset
import FormalRV.Compile.Register.Encoded.EncodedResourceReset
import FormalRV.Compile.Register.Signed.SignedResourceObservation
import FormalRV.Compile.Register.Signed.SignedCCZObservation
import FormalRV.Compile.Register.Block.BlockObservation
import FormalRV.Compile.Register.Logical.LogicalSubsystem
import FormalRV.Compile.Register.Signed.SignedPlacedDelivery
import FormalRV.Compile.Execution.Dynamic.DynamicFileScope
import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Compile.Register.Block.BlockRegister
import FormalRV.Compile.Register.Block.BlockRegisterOperators
import FormalRV.Compile.Register.Inventory.InventoryLogicalLayout
import FormalRV.Compile.Register.Inventory.InventoryPhysicalLayout
import FormalRV.Compile.Register.Inventory.InventoryRegister
import FormalRV.Compile.Register.AddressedTensorTransport
import FormalRV.Compile.Register.Inventory.InventoryRegisterActions
import FormalRV.Compile.Register.Partial.PartialLogicalLayout
import FormalRV.Compile.Register.Partial.PartialLogicalObservation
import FormalRV.Compile.Register.Cursor.CursorLogicalLayout
import FormalRV.Compile.Register.Block.BlockRegisterChecks
import FormalRV.Compile.Register.Inventory.InventoryRegisterChecks
import FormalRV.Compile.Register.Logical.LogicalSubsystemActions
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
import FormalRV.QEC.Semantics.CanonicalSurgery

-- Canonical Hoare rules and the source-specific proof-interface migration.
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds
import FormalRV.Compile.Register.Cursor.CursorRegister
import FormalRV.Compile.Register.Partial.PartialLogicalActions
import FormalRV.Compile.Register.Cursor.CursorRegisterActions
import FormalRV.Compile.Register.EmittedSignedDelivery
import FormalRV.Compile.Register.Cursor.CursorSourceFactors
import FormalRV.Compile.Register.Cursor.CursorSourceActions
import FormalRV.Compile.Register.Cursor.CursorObservationFamily
import FormalRV.Compile.Register.Cursor.CursorOrdinarySemantics
import FormalRV.Compile.Register.Cursor.CursorOrdinaryReplay
import FormalRV.Compile.Register.Cursor.CursorPreparationIsolation
import FormalRV.Compile.Register.Cursor.CursorFreshness
import FormalRV.Compile.Register.Block.BlockFamilyPermutation
import FormalRV.Compile.Register.Encoded.EncodedBlockReset
import FormalRV.Compile.Register.Inventory.InventoryResourceSelection
import FormalRV.Compile.Register.ResourceRebinding
import FormalRV.Compile.Register.Inventory.InventoryBlockChart
import FormalRV.Compile.Register.Inventory.InventoryResourceChart
import FormalRV.Compile.Register.Inventory.InventoryResourceBits
import FormalRV.Compile.Register.Signed.SignedResourceChart
import FormalRV.Compile.Register.Inventory.InventorySignedDelivery
import FormalRV.Compile.Register.Partial.PartialLogicalReduction
import FormalRV.Compile.Register.Cursor.CursorDeliveryReduction
import FormalRV.Compile.Register.Partial.PartialLogicalShadow
import FormalRV.Compile.Register.Logical.LogicalSubsystemComplement
import FormalRV.Compile.Register.Logical.LogicalSubsystemObservation
import FormalRV.Compile.Register.Logical.LogicalSubsystemReset
import FormalRV.Compile.Register.Disjoint.DisjointLogicalSelection
import FormalRV.Compile.Register.Cursor.CursorResourceSelection
import FormalRV.Compile.Register.Partial.PartialLogicalRebind
import FormalRV.Compile.Register.Cursor.CursorRebinding
import FormalRV.Compile.FileCertificate.CursorReachability
import FormalRV.Compile.Preparation.MagicStatePermutation
import FormalRV.Compile.Register.Signed.SignedResourceOrder
import FormalRV.Compile.Register.SpectatorReset
import FormalRV.Compile.Register.Cursor.CursorShadowDelivery
import FormalRV.Compile.Register.WireObservationChart
import FormalRV.Compile.Register.Partial.PartialLogicalObservationChart
import FormalRV.Compile.Register.Disjoint.DisjointLogicalChart
import FormalRV.Compile.Register.Cursor.CursorResourceObservation
import FormalRV.Compile.Register.Disjoint.DisjointRebindingQuantum
import FormalRV.Compile.Register.Inventory.InventoryLogicalResourceChart
import FormalRV.Compile.Register.Inventory.InventoryServiceReset
import FormalRV.Compile.Register.Inventory.InventoryDeliveryModel
import FormalRV.Compile.Register.Cursor.CursorPreparationQuantum
import FormalRV.Compile.Register.Cursor.CursorPreparationReplay
import FormalRV.Compile.FileCertificate.CursorReplayLocals
import FormalRV.Compile.FileCertificate.CursorReplayProbability
import FormalRV.Compile.FileCertificate.CursorFileExecution
import FormalRV.Compile.FileCertificate.InventoryExecutionProperties
import FormalRV.Compile.Register.Partial.PartialLogicalInput
import FormalRV.Compile.Register.Cursor.CursorDeclaredInput
import FormalRV.Compile.FileCertificate.DynamicFileQuantum
import FormalRV.Compile.FileCertificate.DynamicFileProbability
import FormalRV.Compile.FileCertificate.DynamicFileCoverage
import FormalRV.Compile.Injection.ExternalInjectionBranches
import FormalRV.Compile.Injection.NamedInjectionPreparation
import FormalRV.Compile.Injection.Canonical.CanonicalPaddedOperator
import FormalRV.Compile.Register.WireObservationOperators
import FormalRV.Compile.Injection.Canonical.CanonicalInjectionAxes
import FormalRV.Compile.Injection.Canonical.CanonicalInjectionReset
import FormalRV.Compile.Injection.Canonical.CanonicalInjectionRelations
import FormalRV.Compile.Injection.ExternalQuarterExecution
import FormalRV.Compile.Injection.Canonical.CanonicalQuarterExecution
import FormalRV.Compile.Injection.Canonical.CanonicalQuarterChannel
import FormalRV.Compile.Injection.Canonical.CanonicalQuarterCorrect
import FormalRV.Compile.Preparation.PreparedHelperTrace
import FormalRV.Compile.Injection.Canonical.CanonicalHelperDiscard
import FormalRV.Compile.Injection.Canonical.CanonicalQuarterDiscard
import FormalRV.Compile.Injection.Canonical.CanonicalTResetChannel
import FormalRV.Compile.Injection.Canonical.CanonicalTComposition
import FormalRV.Compile.Injection.DisjointHelperObservation
import FormalRV.Compile.Injection.Canonical.CanonicalDataDiscard
import FormalRV.Compile.Injection.Selected.SelectedDataAction
import FormalRV.Compile.Injection.Selected.SelectedQuarterInstrument
import FormalRV.Compile.Injection.Selected.SelectedTChannel
import FormalRV.Compile.Injection.Canonical.CanonicalCompatibleAxes
import FormalRV.Compile.Injection.InjectionRecordInstrument
import FormalRV.Compile.Injection.Selected.SelectedTCorrectness
import FormalRV.Compile.Injection.CertifiedInjectionInstrument
import FormalRV.Compile.Register.Disjoint.DisjointRebindingChart
import FormalRV.Compile.Register.Cursor.CursorRebindingChart
import FormalRV.Compile.Register.CanonicalPreparationChart
import FormalRV.Compile.Register.Signed.SignedResourcePortChart
import FormalRV.Compile.Register.Partial.PartialLogicalSwap
import FormalRV.Compile.Register.Partial.PartialLogicalSwapBits
import FormalRV.Compile.Register.Partial.PartialLogicalIndexBits
import FormalRV.Compile.Register.Partial.PartialLogicalCross
import FormalRV.Compile.Register.Partial.PartialLogicalShadowObservation
import FormalRV.Compile.Code.RotationPrimitive
import FormalRV.Compile.Injection.RotationMatching
import FormalRV.Compile.Injection.Canonical.CanonicalRotation
import FormalRV.Compile.Injection.CertifiedRotationInstrument
import FormalRV.Compile.Injection.Selected.SelectedRotationInstrument

import FormalRV.QParamQEC.TableMax
import FormalRV.Compile.Index.IndexScope
import FormalRV.Compile.Source.SourceFuel
import FormalRV.Compile.Target.TargetFuel
import FormalRV.Compile.FileCertificate.CertifiedFuel
import FormalRV.Compile.Lowering.Resources.ResourcePitch
import FormalRV.Compile.Validation.BandRelocation
import FormalRV.Compile.Execution.Parametric.ParametricReplay
import FormalRV.Compile.Execution.Parametric.ParametricExpansion
import FormalRV.Compile.Lowering.Resources.TableMaxReadControls
import FormalRV.Compile.Validation.FrameComposition
import FormalRV.Compile.Lowering.Resources.ResourceComposition
import FormalRV.Compile.Execution.Parametric.ParametricControlFlow
import FormalRV.QParamQEC.TableMaxFileControls


import FormalRV.Compile.Lowering.Resources.SymbolicBoundControls
import FormalRV.Compile.FileCertificate.ParametricFileCoverage

import FormalRV.Compile.Lowering.Resources.AffinePlacement
import FormalRV.Compile.Lowering.Walk.CompilerContext
import FormalRV.Compile.Lowering.Walk.Loop.LoopEntry
import FormalRV.Compile.Lowering.Calls.CallReturnContext
import FormalRV.Compile.FileCertificate.TraversalCoverage
import FormalRV.Compile.Source.SourceLeafBounds
import FormalRV.Compile.FileCertificate.PhysicalFileCoverage
import FormalRV.Compile.Target.TargetContinuation
import FormalRV.Compile.FileCertificate.ConstructedQuantumCoverage
import FormalRV.Compile.NativePlan.NativePlanArtifact
import FormalRV.Compile.Artifact.ArtifactSourceText
import FormalRV.Compile.Index.MachineResourceProduct
import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveRecordSummary
import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramRecords
import FormalRV.Compile.NativePlan.NativeFamilyArtifact
-- The .qppm -> .qec pass chain, proved and validated (docs/design/QPPM_TO_QEC_PASSES.md).
import FormalRV.Compile.Passes.Desugar
import FormalRV.Compile.Passes.Select.Select
import FormalRV.Compile.Passes.Select.SelectSound
import FormalRV.Compile.Passes.Readout.ReadoutPass
import FormalRV.Compile.Passes.QecSemantics
import FormalRV.Compile.Passes.QecMixture
import FormalRV.Compile.Passes.SurgeryTemplate
import FormalRV.Compile.Passes.Layout.LayoutRules
import FormalRV.Compile.Passes.Fuse.FusePass
import FormalRV.Compile.Passes.Fuse.FusePassSound
import FormalRV.Compile.Passes.FrontPasses
import FormalRV.Compile.Passes.CodeModel
import FormalRV.Compile.Passes.WireView
import FormalRV.Compile.Passes.Layout.LayoutSim
import FormalRV.Compile.Passes.Layout.LayoutKernels
import FormalRV.Compile.Passes.CallScope
import FormalRV.Compile.Passes.Fuse.FusionAlgebra
import FormalRV.Compile.Passes.HadamardGadget
import FormalRV.Compile.Passes.HadamardDensity
import FormalRV.Compile.Passes.Fuse.FuseSource
import FormalRV.Compile.Passes.Fuse.FuseSteps
import FormalRV.Compile.Passes.Layout.LayoutSound
import FormalRV.Compile.Passes.KernelEq
import FormalRV.Compile.Passes.Layout.LayoutConv
import FormalRV.Compile.Passes.Layout.LayoutPitch
import FormalRV.Compile.Passes.Ccz.CczAlgebra
import FormalRV.Compile.Passes.Ccz.CczKind
import FormalRV.Compile.Passes.Ccz.CczTarget
import FormalRV.Compile.Passes.Ccz.CczChain
import FormalRV.Compile.Passes.Fuse.FuseWeights
import FormalRV.Compile.Passes.Ccz.CczSource
import FormalRV.Compile.Passes.Ccz.CczPair
import FormalRV.Compile.Passes.Ccz.CczSound
import FormalRV.Compile.Passes.Toffoli.ToffoliAlgebra
import FormalRV.Compile.Passes.Toffoli.ToffoliSource
import FormalRV.Compile.Passes.Toffoli.ToffoliSound
import FormalRV.Compile.Passes.Layout.LayoutMain
import FormalRV.Compile.Passes.Layout.LayoutCall
import FormalRV.Compile.Passes.Layout.LayoutDerive
import FormalRV.Compile.Passes.EndToEnd.EndToEnd
import FormalRV.Compile.Passes.Hygiene
import FormalRV.Compile.Passes.Allocation.Allocation
import FormalRV.Compile.Passes.Allocation.AllocationSound
import FormalRV.Compile.Passes.Validate.Validate
import FormalRV.Compile.Passes.Validate.ValidateRenamed
import FormalRV.Compile.Passes.Encoding.EncodingInstance
import FormalRV.Compile.Passes.Certify.Certify
import FormalRV.Compile.Passes.Allocation.Resolved
import FormalRV.Compile.Passes.Allocation.Allocated
import FormalRV.Compile.Passes.Layout.LayoutBridge
import FormalRV.Compile.Passes.Layout.LayoutSplit
import FormalRV.Compile.Passes.Layout.LayoutSplitValidate
import FormalRV.Compile.Passes.Readout.ReadoutTemplate
import FormalRV.Compile.Passes.Certify.CertifyDistinct
import FormalRV.Compile.Passes.Allocation.AllocatedM
import FormalRV.Compile.Passes.Allocation.AllocationSoundM
import FormalRV.Compile.Passes.CallScopeM
import FormalRV.Compile.Passes.Ccz.CczChainM
import FormalRV.Compile.Passes.Ccz.CczSoundM
import FormalRV.Compile.Passes.Ccz.CczTargetM
import FormalRV.Compile.Passes.Certify.CertifyDistinctM
import FormalRV.Compile.Passes.Certify.CertifyDistinctMulti
import FormalRV.Compile.Passes.Certify.CertifyDistinctSeg
import FormalRV.Compile.Passes.Certify.CertifyM
import FormalRV.Compile.Passes.Encoding.EncodingInstanceM
import FormalRV.Compile.Passes.Encoding.EncodingInstancePadM
import FormalRV.Compile.Passes.EndToEnd.EndToEndM
import FormalRV.Compile.Passes.EndToEnd.EndToEndMulti
import FormalRV.Compile.Passes.EndToEnd.EndToEndMultiPad
import FormalRV.Compile.Passes.EndToEnd.EndToEndPassesM
import FormalRV.Compile.Passes.EndToEnd.EndToEndValidateM
import FormalRV.Compile.Passes.FamilyTable
import FormalRV.Compile.Passes.Fuse.FusePassSoundL
import FormalRV.Compile.Passes.Fuse.FusionL
import FormalRV.Compile.Passes.Layout.LayoutBridgeM
import FormalRV.Compile.Passes.Layout.LayoutCallM
import FormalRV.Compile.Passes.Layout.LayoutCallS
import FormalRV.Compile.Passes.Layout.LayoutDeriveM
import FormalRV.Compile.Passes.Layout.LayoutMainM
import FormalRV.Compile.Passes.Layout.LayoutRulesM
import FormalRV.Compile.Passes.Layout.LayoutSimM
import FormalRV.Compile.Passes.Layout.LayoutSoundFusedBM
import FormalRV.Compile.Passes.Layout.LayoutSoundFusedM
import FormalRV.Compile.Passes.Layout.LayoutSoundHadM
import FormalRV.Compile.Passes.Layout.LayoutSoundM
import FormalRV.Compile.Passes.Layout.LayoutSoundPairM
import FormalRV.Compile.Passes.Layout.LayoutSplitM
import FormalRV.Compile.Passes.Layout.LayoutSplitValidateM
import FormalRV.Compile.Passes.PadK
import FormalRV.Compile.Passes.Readout.ReadoutPassL
import FormalRV.Compile.Passes.Register.RegisterCat
import FormalRV.Compile.Passes.Register.RegisterSegs
import FormalRV.Compile.Passes.Register.RegisterSegsPad
import FormalRV.Compile.Passes.Allocation.ResolvedM
import FormalRV.Compile.Passes.Select.SelectLayout
import FormalRV.Compile.Passes.Select.SelectLayoutBridge
import FormalRV.Compile.Passes.Select.SelectLayoutGlobal
import FormalRV.Compile.Passes.SingleFamily.SingleFamily
import FormalRV.Compile.Passes.SingleFamily.SingleFamilyFull
import FormalRV.Compile.Passes.SingleFamily.SingleFamilyLibrary
import FormalRV.Compile.Passes.Toffoli.ToffoliBridge
import FormalRV.Compile.Passes.Toffoli.ToffoliSoundM
import FormalRV.Compile.Passes.Validate.ValidateLedgerM
import FormalRV.Compile.Passes.Validate.ValidateM
import FormalRV.Compile.Passes.Validate.ValidateRenamedM
import FormalRV.Compile.Passes.ClonePass
import FormalRV.Compile.Passes.MoveSound
import FormalRV.Compile.Passes.StreamZ
import FormalRV.Compile.Passes.Fuse.FanGuard
import FormalRV.Compile.Passes.Locality
import FormalRV.Compile.Passes.MagicDelivery
import FormalRV.Compile.Passes.Fuse.FanObligation
import FormalRV.Compile.Passes.ExtractBlocks
import FormalRV.Compile.Passes.Fuse.FuseFan
import FormalRV.Compile.Passes.Layout.LayoutSoundFanM
import FormalRV.Resource.Runtime.FactorySupply
import FormalRV.Resource.Runtime.LongestPath
import FormalRV.Resource.Runtime.Regressions
import FormalRV.Resource.Runtime.WrittenSpec

import FormalRV.Shor.JonesToffoli
