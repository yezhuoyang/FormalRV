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

The Gidney 2025 paper audit: the modules of `FormalRV/Audit/Gidney2025`, plus the lane's compilation
and validation tops, which no other aggregator imports.

It also builds the compilation and validation modules that the paper's Compilation README lists as
checked guarantees (`EndToEnd` through `PrintedSpec`, `SpecText`, `ArtifactMeetsSpecCT`) and its
paper point, which no other aggregator imports.

It also builds the derivation of the S2 repair's stage 6 (docs/design/GIDNEY2025_S2_REPAIR.md, §4c):
the general residue arithmetic `FormalRV.Shor.Program.Gidney2025Residue{CRT,Distance,Deviation}`
(theorems T2 and T3) and the window residues `Primes/HoareResidueWindowWord` (theorem T1, with
`FormalRV.Shor.Witness.WindowProductWord`) and the accumulator word against the ideal word
`Composition/Success/AccumulatorDeviation` (theorem T4 modulo
`Primes/HoareResidueReconstruction.CrtUnits`) with its paper point
`Validation/PaperPointAccumulator` (T4 with no hypothesis left;
`FormalRV.Shor.Witness.RSA2048Residue.Distinct`) and the masked state against the ideal masked state
`Composition/Success/MaskedStateDistance` (theorem T5, with the cyclic intervals of
`FormalRV.Shor.Program.Gidney2025ResidueInterval`) and the program's success mass against the ideal
word's under the program's own readout `Composition/Success/TopWordMass` (theorem T6, with the
readout chain on any family `Composition/Success/TopFamChain`, its completeness
`Composition/Success/TopFamComplete` and the root forms of the event bound
`FormalRV.QParamSpec.Basis.Probability.PureEventSqrt`) with the paper point of both
`Validation/PaperPointMaskedState`, and the readout phase at full precision
`Composition/Success/TopQftKernel` with `Readout/Fourier/QftReadPhaseKernel` (the exact part of
theorem T7; finding S14 of the audit), which no other aggregator imports. Theorem T9
(`Composition/Success/TopAssumption2`, the paper's Assumption 2 on the ideal masked state and the
success mass it gives) and theorem T7 (`Composition/Success/TopReadoutGap`, the readout gap from the
parsed `requires`, over `Readout/Fourier/QftReadPhaseBanded` and
`FormalRV.QParamSpec.Basis.Readout.AdaptiveReadout`) are reached through `Composition/Top/TopRow4`.
Theorem T8 (`Composition/Success/TopAssumption2Faithful`: with no mask and no truncation the ideal
masked mass is the Ekerå–Håstad probability) is a check of the assumption's definition that no top
theorem uses; it is built from here.

Build it with `lake build FormalRV.Targets.Gidney2025`. It is part of `FormalRV.Targets.All`, not of
the default target.
-/
