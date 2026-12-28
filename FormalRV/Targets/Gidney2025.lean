import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitness
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessAdmissible
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessApproxSum
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.CxCascade
import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrep
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.ModAddBackRow
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.MzOutcomes
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ScatterBand
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.Unloop2RowCorrect
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.VentCorrect
import FormalRV.Audit.Gidney2025.Semantic.Contracts.TransplantedLeafSpecs
import FormalRV.Audit.Gidney2025.Semantic.Composition.TwoSemanticsBridge
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopNonvacuous
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Gradient
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Geometry
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyParentContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyChannel
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyLowering
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyInnerHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyInnerInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3ValueArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyOuterInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyWorkAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyFootprint
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyTargetDensity
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyInputExact
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyCondition
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyCallees
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyDefEnv
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyPhysical
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyParentCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3WriterAlgebra
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyFrame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyInput
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StateCore
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4Compare
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4AddBackRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4ConditionalRows
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutGraphRetain
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointEndToEnd
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointMultiRun
import FormalRV.Audit.Gidney2025.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Inst
import FormalRV.Audit.Gidney2025.Semantic.Compilation.SpecText
import FormalRV.Shor.Program.Gidney2025ResidueDeviation
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareResidueWindowWord
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.AccumulatorDeviation
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointAccumulator
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.MaskedStateDistance
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopWordMass
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointMaskedState
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopQftKernel
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopAssumption2Faithful
import FormalRV.Audit.Gidney2025.Resource.Runtime.HierarchicalRuntime
import FormalRV.Audit.Gidney2025.Semantic.Composition.FullSemanticCorrectness

/-!
# Build target `FormalRV.Targets.Gidney2025`

The audit of the Gidney 2025 paper: the modules of `FormalRV/Audit/Gidney2025`, including the
compilation and validation modules that the README of `Semantic/Compilation` lists as checked
guarantees, and the paper's parameter point.

It also builds theorems T1–T9 of `docs/design/GIDNEY2025_S2_REPAIR.md` (§4c), which bound the
success mass of the approximate residue arithmetic. Under `Semantic/`:

* T1: `Primes/HoareResidueWindowWord`. T2 and T3:
  `FormalRV.Shor.Program.Gidney2025Residue{CRT,Distance,Deviation}`.
* T4: `Composition/Success/AccumulatorDeviation`, at the paper point
  `Validation/PaperPointAccumulator`.
* T5 and T6: `Composition/Success/MaskedStateDistance` and `Composition/Success/TopWordMass`, at the
  paper point `Validation/PaperPointMaskedState`.
* T7: `Composition/Success/TopQftKernel` (the readout phase at full precision) and
  `Composition/Success/TopReadoutGap`.
* T8: `Composition/Success/TopAssumption2Faithful`. With no mask and no truncation the ideal masked
  mass is the Ekerå–Håstad probability. It checks the definition of the assumption, and no top
  theorem uses it.
* T9: `Composition/Success/TopAssumption2`, the paper's Assumption 2 and the success mass it gives.

Build it with `lake build FormalRV.Targets.Gidney2025`. It is part of `FormalRV.Targets.All`, not of
the default target.
-/
