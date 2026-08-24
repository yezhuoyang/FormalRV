import FormalRV.QEC.LDPCMatrix
import FormalRV.QEC.GF2Linear
import FormalRV.QEC.GF2Linearity
import FormalRV.QEC.GF2Rank
import FormalRV.QEC.GF2Witness
import FormalRV.QEC.Homology.CSSComplex
import FormalRV.QEC.CSSCode
import FormalRV.QEC.CodeDimension
import FormalRV.QEC.FrontendAlgebraic
import FormalRV.QEC.StabilizerScheduleVerify
import FormalRV.QEC.Logical
import FormalRV.QEC.LogicalFinder
import FormalRV.QEC.LogicalGenuine
import FormalRV.QEC.LogicalMeasurementGeneral
import FormalRV.QEC.LPCssCondition
import FormalRV.QEC.LogicalValidity
import FormalRV.QEC.QECCodeInstances
import FormalRV.QEC.Instances
import FormalRV.QEC.LPInstancesValid
import FormalRV.QEC.Addressing
import FormalRV.QEC.GateSyndromeWorkedExample
import FormalRV.QEC.SmallCodeValidity
import FormalRV.QEC.StabilizerCode
import FormalRV.QEC.CodeBuilders
import FormalRV.QEC.BlockAddressing
import FormalRV.QEC.LogicalLayout.GlobalIndex
import FormalRV.QEC.LogicalLayout.Labeling
import FormalRV.QEC.LogicalLayout.Notation
import FormalRV.QEC.LogicalLayout.PhysicalCompile
import FormalRV.QEC.LogicalLayout.MagicMerge
import FormalRV.QEC.LogicalLayout.StimDriver
import FormalRV.QEC.LogicalLayout.Geometry
import FormalRV.QEC.LogicalLayout.FixedBoard
import FormalRV.QEC.LogicalLayout.DerivedRoutingBridge
import FormalRV.QEC.LatticeSurgery.LaSre
import FormalRV.QEC.LatticeSurgery.MajorityGate
import FormalRV.QEC.LatticeSurgery.MajorityGateLaS
import FormalRV.QEC.LatticeSurgery.CNOTFromLaSsynth
import FormalRV.QEC.LatticeSurgery.CZFromLaSsynth
import FormalRV.QEC.LatticeSurgery.HFromLaSsynth
import FormalRV.QEC.LatticeSurgery.SFromLaSsynth
import FormalRV.QEC.LatticeSurgery.Weld
import FormalRV.QEC.LatticeSurgery.MixedMergeWeld
import FormalRV.QEC.LatticeSurgery.FaithfulMixedMerge
import FormalRV.QEC.LatticeSurgery.ConjugationWeld
import FormalRV.QEC.LatticeSurgery.ProgramAssembly
import FormalRV.QEC.LatticeSurgery.WeldComposition
import FormalRV.QEC.LatticeSurgery.ChainComposition
import FormalRV.QEC.LatticeSurgery.Pad
import FormalRV.QEC.LatticeSurgery.Routing
import FormalRV.QEC.LatticeSurgery.RoutedMerge
import FormalRV.QEC.LatticeSurgery.RoutedSchedule
import FormalRV.QEC.LatticeSurgery.RoutedParallel
import FormalRV.QEC.LatticeSurgery.CliffordFrame
import FormalRV.QEC.LatticeSurgery.MixedMergeGen
import FormalRV.QEC.LatticeSurgery.Dispatch
import FormalRV.QEC.LatticeSurgery.WidthScaling
import FormalRV.QEC.LatticeSurgery.WidthScalingStep2
import FormalRV.QEC.LatticeSurgery.WidthScalingStep2b
import FormalRV.QEC.LatticeSurgery.WidthScalingXMerge
import FormalRV.QEC.LatticeSurgery.WidthScalingHetero
import FormalRV.QEC.LatticeSurgery.WidthScalingHeteroPorts
import FormalRV.QEC.LatticeSurgery.WidthScalingResources
import FormalRV.QEC.LatticeSurgery.GenuineRotation
import FormalRV.QEC.LatticeSurgery.GenuineMixedY
import FormalRV.QEC.LatticeSurgery.BasisChangeComposition
import FormalRV.QEC.LatticeSurgery.WidthScalingYMeasure
import FormalRV.QEC.LatticeSurgery.WidthScalingYChain
import FormalRV.QEC.LatticeSurgery.CrossLayerHetero
import FormalRV.QEC.LatticeSurgery.PauliFrame
import FormalRV.QEC.LatticeSurgery.EndToEndCert
import FormalRV.QEC.LogicalLayout.Threader
import FormalRV.QEC.LogicalLayout.FrameTracker
import FormalRV.QEC.LogicalLayout.Compiler
import FormalRV.QEC.LogicalLayout.Bridge
import FormalRV.QEC.LogicalLayout.CompileReport
import FormalRV.QEC.LogicalLayout.FrameComplete
import FormalRV.QEC.Gidney21.ShorBlockDemo
import FormalRV.QEC.Gidney21.CuccaroAdderDemo
import FormalRV.QEC.Gidney21.ModMultDemo
import FormalRV.QEC.LogicalLayout.PlacedGadgetRouting
import FormalRV.QEC.Gidney21.ComposedSemantic
import FormalRV.QEC.Gidney21.BasisFrame
import FormalRV.QEC.Gidney21.ColorEnforcing
import FormalRV.QEC.Gidney21
import FormalRV.QEC.LogicalLayout.Examples
import FormalRV.QEC.LatticeSurgery.LDPCSurgery
import FormalRV.QEC.LatticeSurgery.MixedMergeCSS
import FormalRV.QEC.LatticeSurgery.SurgeryReadout
import FormalRV.QEC.LatticeSurgery.SurgeryCorrect
import FormalRV.QEC.LatticeSurgery.SurgeryReduction
import FormalRV.QEC.LatticeSurgery.SurgerySchedule
import FormalRV.QEC.LatticeSurgery.MagicInjectionSurgery
import FormalRV.QEC.LatticeSurgery.SurgeryDemoSurface
import FormalRV.QEC.LatticeSurgery.SurgeryDemoMerge
import FormalRV.QEC.LatticeSurgery.SurgeryDemoCNOT
import FormalRV.QEC.LatticeSurgery.SurgeryDemoSteane
import FormalRV.QEC.LatticeSurgery.SurfaceShorResourceCount
import FormalRV.QEC.LatticeSurgery.StimEmit
import FormalRV.QEC.LatticeSurgery.ScheduleEmit
import FormalRV.QEC.LatticeSurgery.LaSsynthImport
import FormalRV.QEC.Circuit.PhysCircuit
import FormalRV.QEC.Circuit.SyndromeExtraction
import FormalRV.QEC.Circuit.ExtractionCount
-- The `.qec` surface's physical resource model (`QEC_SURFACE_DESIGN.md`).  ⚠ Wired in here on
-- purpose: a module with no importer is an ORPHAN, invisible to the root build and to every gate,
-- so its `#print axioms`-clean theorems would never be re-checked by CI.
import FormalRV.QParamQEC.ResourceModel
import FormalRV.QParamQEC.ResourceModelPins
import FormalRV.QParamQEC.Layout
import FormalRV.QParamQEC.LayoutPins
import FormalRV.QParamQEC.Statements
import FormalRV.QParamQEC.StatementsPins
import FormalRV.QParamQEC.Parser
import FormalRV.QParamQEC.ParserProgram
import FormalRV.QParamQEC.FromQec
import FormalRV.QParamQEC.FromQecPins
import FormalRV.QParamQEC.ExampleCorpus
import FormalRV.QParamQEC.Examples
-- ⚠⚠ THE SPEC LAYER WAS THE ORPHAN THE COMMENT ABOVE WARNS ABOUT.  `QParamSpecQEC` holds a `.qec`
-- file to its DECLARED COST, and `QEC/Exercises/Corpus.lean` binds the six generated programs — and
-- NOTHING imported either, so `lake build FormalRV` never reached them.  Every `#guard`, every
-- negative control and every `specQECCostOK` refusal only ran if a human built those modules BY
-- NAME.  A resource obligation outside the build graph is a document, not a gate.
import FormalRV.QEC.Exercises.Corpus
import FormalRV.QParamSpecQEC.Spec
import FormalRV.QParamSpecQEC.Pins
import FormalRV.QEC.Circuit.CircuitSemantics
import FormalRV.QEC.Time.LogicalCycle
import FormalRV.QEC.LatticeSurgery.XSurgeryBuilder
import FormalRV.QEC.LatticeSurgery.ZSurgeryBuilder
import FormalRV.QEC.Codes.Surface.SurfaceChain
import FormalRV.QEC.Codes.Surface.SurfaceFamily
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Codes.Surface.RotatedLogical
import FormalRV.QEC.Codes.HypergraphProduct.HGPChain
import FormalRV.QEC.Codes.HypergraphProduct.HGPFamily
import FormalRV.QEC.Codes.BivariateBicycle.BBChain
import FormalRV.QEC.Codes.BivariateBicycle.BBFamily
import FormalRV.QEC.Codes.LiftedProduct.LPChain
import FormalRV.QEC.Codes.LiftedProduct.LPFamily
import FormalRV.QEC.Codes.LiftedProduct.LPTinyBasisImport
import FormalRV.QEC.Codes.LiftedProduct.LPTinyBasisFullCert
import FormalRV.QEC.Codes.LiftedProduct.LP16Indexing
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryCostModel
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.QEC.Codes.LiftedProduct.LPPPMCompileCorrect
import FormalRV.QEC.Codes.LiftedProduct.LPScheduleCompose
-- ⚠ A NEW MODULE MUST BE IMPORTED HERE OR CI NEVER BUILDS IT.  `LPStabilizerWeight` proves the
-- paper-quoted stabilizer weights (8 for lpproc, 10 for lp24) on the REAL codes at full size.
import FormalRV.QEC.Codes.LiftedProduct.LPStabilizerWeight
-- `LPRingCss` closes `css_condition` for lp16/lp20/lp24/lpproc — the "honest residue" the
-- `Instances` header carried.  Ring-level check (15×34 / 21×58), so the cost is ℓ-independent.
import FormalRV.QEC.Codes.LiftedProduct.LPRingCss
-- The ancilla system for measuring an ARBITRARY logical Pauli (chain +
-- prefix-sum deformation); correct for every CSS code, deliberately not optimal.
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryAncilla
-- Address -> ring-certified logical measurement on the real [[1122,148]] processor code.
import FormalRV.QEC.Codes.LiftedProduct.LPProcAddressable
-- Parallel PPM layers in the paper's own model: logically disjoint measurements.
import FormalRV.QEC.Codes.LiftedProduct.LPParallelPPM
import FormalRV.QEC.Semantics.PauliSymplectic
import FormalRV.QEC.Semantics.GottesmanAppend
import FormalRV.QEC.Semantics.PauliEncode
import FormalRV.QEC.Semantics.SimSquare
import FormalRV.QEC.Semantics.SimSquareControls
import FormalRV.QEC.Semantics.ProgramSimulation
import FormalRV.QEC.Semantics.MixedAxisLoss
import FormalRV.QEC.Semantics.EncBasisDirectSum
import FormalRV.QEC.Semantics.BlockHomogeneous
import FormalRV.QEC.Semantics.ProgramCompile
import FormalRV.QEC.Semantics.LoweringComplete
import FormalRV.QEC.Semantics.CliffordGadget
import FormalRV.QEC.Semantics.MagicTeleport
import FormalRV.QEC.Semantics.SyndromeAtScale
import FormalRV.QEC.Semantics.SupportSplit
import FormalRV.QEC.Semantics.GadgetCirc
import FormalRV.QEC.Semantics.SyscallInsertion
import FormalRV.QEC.Semantics.ProgramAdmission
import FormalRV.QEC.Semantics.SpaceColumn
import FormalRV.QEC.Semantics.BatchSurgery
import FormalRV.QEC.Semantics.BatchRank
import FormalRV.QEC.Semantics.BatchSem
import FormalRV.QEC.Semantics.SympGadgetVerifier
import FormalRV.QEC.Semantics.LPGadgetSuite
import FormalRV.QEC.Semantics.BatchWitness
import FormalRV.QEC.Semantics.BatchEncoding
import FormalRV.QEC.Semantics.BatchDecode
import FormalRV.QEC.Semantics.BatchCompile
import FormalRV.QEC.Semantics.SympGadgetLocality
import FormalRV.QEC.Semantics.PPMInstrument
import FormalRV.QEC.Semantics.SympCommBridge
import FormalRV.QEC.Semantics.IsotropyReduction
import FormalRV.QEC.Semantics.ParallelPPMCapstone
import FormalRV.QEC.Semantics.ParallelPPMGeneral
import FormalRV.QEC.Semantics.ShorLPResource
import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.QEC.Semantics.LogicalPPMCompile
import FormalRV.QEC.Semantics.PPMLayerCompat
import FormalRV.QEC.Semantics.CompiledAdmission
import FormalRV.QEC.Semantics.ExtractionAtScale
import FormalRV.QEC.Semantics.BankedAdmission
import FormalRV.QEC.Semantics.DecoderService
import FormalRV.QEC.Semantics.BandwidthWindow
import FormalRV.QEC.Semantics.Adapt
import FormalRV.QEC.Parametric.IQFTSeamsClosed
import FormalRV.QEC.Syscall.PPMContract

-- Parametric, printable PPM -> surface-code lowering (statement-dependent).
import FormalRV.QEC.Parametric.Lower
import FormalRV.QEC.Parametric.Separation
import FormalRV.QEC.Parametric.Wellformed
import FormalRV.QEC.Parametric.CssAxis
import FormalRV.QEC.Parametric.Cnot
import FormalRV.QEC.Parametric.RoutingContract
import FormalRV.QEC.Parametric.Surgery
import FormalRV.QEC.Parametric.SurgeryCorrect
import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.QEC.Parametric.ShorSeams
import FormalRV.QEC.Parametric.OracleSeams
import FormalRV.QEC.Parametric.ResourceLayers
import FormalRV.QEC.Parametric.MagicCensus
import FormalRV.QEC.Parametric.PhysicalResource
import FormalRV.QEC.Parametric.PhysProg
import FormalRV.QEC.Parametric.PhysProgCorrect
import FormalRV.QEC.Parametric.CycleModel
import FormalRV.QEC.Parametric.GateCensus
import FormalRV.QEC.Parametric.LoopSound
import FormalRV.QEC.Parametric.LasProtocol
import FormalRV.QEC.Parametric.Adversarial
import FormalRV.QEC.SyscallStudy.Calibration
import FormalRV.QEC.SyscallStudy.Arithmetic
import FormalRV.QEC.Kernel.ResourceKernel
import FormalRV.QEC.Kernel.Bridge
import FormalRV.QEC.Kernel.Adaptive
import FormalRV.QEC.Kernel.LPauli
import FormalRV.QEC.Kernel.LocalInstr
import FormalRV.QEC.Kernel.Syscall
import FormalRV.QEC.Kernel.StabUpdate
import FormalRV.QEC.Kernel.Phases
import FormalRV.QEC.Kernel.StmtSem
import FormalRV.QEC.Kernel.Gadgets
import FormalRV.QEC.Kernel.ShorD25
import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Audit
import FormalRV.QEC.Kernel.Independence
import FormalRV.QEC.Kernel.Residency
import FormalRV.QEC.Kernel.Routing
import FormalRV.QEC.Kernel.Wellformed
import FormalRV.QEC.Kernel.Discipline
import FormalRV.QEC.Kernel.Board
import FormalRV.QEC.Kernel.MagicWeld
import FormalRV.QEC.Kernel.ShorBoard
import FormalRV.QEC.Kernel.ShorIndexed
import FormalRV.QEC.Kernel.LowerCorrect
import FormalRV.QEC.Kernel.ExtractionWeld
import FormalRV.QEC.Kernel.DeviceContract
import FormalRV.QEC.Kernel.ShorResource
import FormalRV.QEC.Kernel.Sensitivity
import FormalRV.QEC.Kernel.ShorGrounded
import FormalRV.QEC.Kernel.SyndromeLoad
import FormalRV.QEC.Kernel.ShorFeasible
import FormalRV.QEC.Kernel.FactoryModel
import FormalRV.QEC.Kernel.SystemGaps
import FormalRV.QEC.Kernel.LPWeight
import FormalRV.QEC.Kernel.LPPPM
import FormalRV.QEC.Kernel.DecodeColumn
import FormalRV.QEC.Kernel.Exec
import FormalRV.QEC.Kernel.Syntax
import FormalRV.QEC.Kernel.Genuine
import FormalRV.QEC.Kernel.Refinement
import FormalRV.QEC.Kernel.Timing
import FormalRV.QEC.Parametric.Syntax
-- ★ The READER for `IdxExpr`, moved down from `QParamSys/Parser.lean` so the `.qec` surface can
--   reach it without importing UP into the System layer.  One reader, beside its printer.
import FormalRV.QEC.Parametric.IdxRead
import FormalRV.QEC.Parametric.Render
import FormalRV.QEC.Parametric.RenderCheck

/-!
# FormalRV.QEC

The QEC layer: the *demand side* of fault-tolerant Shor, assuming infinitely many
**virtual qubits** (no hardware mapping, no system calls — those live in
`FormalRV.System`, the supply side that answers whether a finite machine can run
this in a given time).

Contents:
* GF(2) toolkit + code mathematics (CSS codes, code families surface/HGP/BB/LP,
  logical operators, code dimension).
* `LatticeSurgery/` — lattice-surgery gadgets over arbitrary CSS codes: syntax
  (`SurgeryGadget`), decidable structural verification, stabilizer semantics
  (the gadget implements the target logical Pauli measurement), schedules,
  resource counts (incl. per-check syndrome ancillas), and Stim emitters.

This umbrella imports every module under `QEC/`.
-/
