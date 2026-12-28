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
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Channel
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Lowering
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3ValueArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2OuterInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Call
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2WorkAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2Footprint
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2TargetDensity
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2InputExact
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Condition
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Callees
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2DefEnv
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Physical
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3WriterAlgebra
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2Frame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2Input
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
