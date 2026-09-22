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
import FormalRV.QParamSpecPPM.ApproximateObligation
import FormalRV.QParamSpecPPM.CertifiedObligation
import FormalRV.QParamSpecPPM.FlushCertificate
import FormalRV.QParamSpecPPM.AllocatorStructure
import FormalRV.QParamSpecPPM.PendingCertifiedSpec

-- L3 `.qec`: the logical QEC program, parser + renderer + lowering.
import FormalRV.QParamQEC.Examples
import FormalRV.QParamQEC.FilePins
import FormalRV.QParamQEC.FromQecPins
import FormalRV.QParamQEC.LayoutPins

-- The shared symbolic-arithmetic normal form (docs/design/SYMBOLIC_ARITHMETIC_PLAN.md):
-- the verified normaliser, its shape pins, and the bridges from `GExpr` and `IdxExpr`.
import FormalRV.Core.Symbolic.Pins
import FormalRV.Core.Symbolic.TacticPins
import FormalRV.QParamQEC.NExprOfGExpr
import FormalRV.QParamPPM.CanonExprs
import FormalRV.QParamQEC.NExprOfIdxExpr
import FormalRV.QParamQEC.NExprBridgePins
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

-- The specification language at the `.sysprog` layer.
import FormalRV.QParamSpecSys.BoundsProofs
import FormalRV.QParamSpecSys.Pins

-- One folder per example: its artifacts and its own proofs (see Examples/README.md).
import FormalRV.Examples
import FormalRV.Examples.Primer.NparHPPMSpecSat
import FormalRV.Examples.Primer.NparHApproximateSpec
import FormalRV.Examples.Primer.RzLadderApproximation
import FormalRV.Examples.Primer.RzLadderCertificate
import FormalRV.Examples.Primer.RzLadderPendingCertificate

-- The per-paper lanes, stated against the parsed artifacts.
import FormalRV.Audit.CainXu2026.ComposeFromGadgets
import FormalRV.Audit.CainXu2026.FrameInEnsures
import FormalRV.Audit.CainXu2026.ResourceProof
import FormalRV.Audit.CompositionRuleHasTeeth
import FormalRV.Audit.ExpMeasureOutcomes
import FormalRV.Audit.Gidney2025.ResourceWitness
import FormalRV.Audit.Gidney2025.ResourceWitnessAdmissible
import FormalRV.Audit.Gidney2025.ResourceWitnessApproxSum
import FormalRV.Audit.Gidney2025.Semantic.CxCascade
import FormalRV.Audit.Gidney2025.Semantic.GradientPrep
import FormalRV.Audit.Gidney2025.Semantic.ModAddBackRow
import FormalRV.Audit.Gidney2025.Semantic.MzOutcomes
import FormalRV.Audit.Gidney2025.Semantic.ScatterBand
import FormalRV.Audit.Gidney2025.Semantic.Unloop2RowCorrect
import FormalRV.Audit.Gidney2025.Semantic.VentCorrect
import FormalRV.Audit.Gidney2025.TransplantedLeafSpecs
import FormalRV.Audit.Gidney2025.TwoSemanticsBridge
import FormalRV.Audit.GidneyEkera2021.FullSyscallListing
import FormalRV.Audit.GidneyEkera2021.ResourceProof
import FormalRV.Audit.PlacementFixesRecords
import FormalRV.Audit.PlacementOnSpecBands
import FormalRV.Audit.RecursiveDefinesAndFuel
import FormalRV.Audit.SpecLinesThatBindNothing
import FormalRV.Audit.SpecSatImpliesShorFactors
import FormalRV.Audit.SpecSatWeld
import FormalRV.Audit.UniformOutcomes
import FormalRV.Audit.Vanilla
import FormalRV.Audit.Vanilla.ShorSysObligations
import FormalRV.Audit.Vanilla.SystemBounds.Layers
import FormalRV.Audit.Vanilla.SystemBounds.LeafPPM
import FormalRV.Audit.Vanilla.SystemBounds.PPMCountSym
import FormalRV.Audit.Vanilla.SystemBounds.Papers

-- Descent between layers: circuit -> rotations -> PPM.
import FormalRV.Descent.EmitterGadgetSoundness
import FormalRV.Descent.LowerFlatNDenote
import FormalRV.Descent.MeasureStage
import FormalRV.Descent.PPMLoopCallRules
import FormalRV.Descent.PushEmbed
import FormalRV.Descent.SuccessBound

-- QEC codes, kernel and semantics backing the `.qec` layer.
import FormalRV.QEC.Circuit.DecodePayload
import FormalRV.QEC.Codes.LiftedProduct.LPCheckCount
import FormalRV.QEC.Kernel.Bridge
import FormalRV.QEC.Kernel.ExtractionWeld
import FormalRV.QEC.Kernel.Independence
import FormalRV.QEC.Kernel.LPPPM
import FormalRV.QEC.Kernel.LPWeight
import FormalRV.QEC.Kernel.LowerCorrect
import FormalRV.QEC.Kernel.MagicWeld
import FormalRV.QEC.Kernel.Refinement
import FormalRV.QEC.Kernel.Sensitivity
import FormalRV.QEC.Kernel.ShorBoard
import FormalRV.QEC.Kernel.SystemGaps
import FormalRV.QEC.Kernel.Timing
import FormalRV.QEC.Parametric.Adversarial
import FormalRV.QEC.Parametric.LoopSound
import FormalRV.QEC.Parametric.PhysProgCorrect
import FormalRV.QEC.Parametric.RenderCheck
import FormalRV.QEC.Semantics.BatchSem
import FormalRV.QEC.Semantics.BatchWitness
import FormalRV.QEC.Semantics.LayerScheduleW
import FormalRV.QEC.Semantics.MixedAxisLoss
import FormalRV.QEC.Semantics.ProgramAdmission
import FormalRV.QEC.Semantics.SpaceColumn

-- Pauli-product measurement syntax and semantics backing the `.qppm` layer.
import FormalRV.PPM.Proofs.PPMSyntaxPins

-- System-level scheduling and physical lowering backing the `.sysprog` layer.
import FormalRV.System.PhysicalLowering
import FormalRV.System.ShorSchedule
import FormalRV.System.SurfacePPMListing

-- Shor program adapters and the frozen-program semantics rails.
import FormalRV.Shor.Program.AuditManifest
import FormalRV.Shor.Program.CostSymDemo
import FormalRV.Shor.Program.CostSymFast
import FormalRV.Shor.Program.CostSymTests
import FormalRV.Shor.Program.Gidney2025Phaseup
import FormalRV.Shor.Program.Gidney2025Residue
import FormalRV.Shor.Program.QCLA
import FormalRV.Shor.ProgramAdapters.EflatCongr
import FormalRV.Shor.ProgramAdapters.GE2021.CallFactorsLower
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.HadamardChannel
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.UnlookupChannel
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.ReleaseDefect
import FormalRV.Shor.ProgramAdapters.GE2021.StraightLineLeafSemantics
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
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairFragment
import FormalRV.Shor.ProgramAdapters.SignedLoop
import FormalRV.Shor.ProgramAdapters.Workspace.Witness

-- The inter-layer proof-obligation interface.
import FormalRV.Contract.Instances.CompilerIR

-- Code construction and ideal merge/split correctness for the OCaml compiler.
import FormalRV.Compile.CanonicalProduct
import FormalRV.Compile.CanonicalStabilizer
import FormalRV.Compile.MergedRank
import FormalRV.QEC.LatticeSurgery.VerifiedMergedCode
import FormalRV.QEC.Semantics.CanonicalSurgery

-- Canonical Hoare rules and the source-specific proof-interface migration.
import FormalRV.Audit.Hoare
