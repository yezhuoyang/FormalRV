import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitness
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessAdmissible
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessApproxSum
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.CxCascade
import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrep
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddBackRow
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.MzOutcomes
import FormalRV.Audit.Gidney2025.Semantic.Composition.ScatterBand
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.Unloop2RowCorrect
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.VentCorrect
import FormalRV.Audit.Gidney2025.Semantic.Contracts.TransplantedLeafSpecs
import FormalRV.Audit.Gidney2025.Semantic.Composition.TwoSemanticsBridge
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopNonvacuous
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareComparePlacement
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3AddBackHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Contract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CopyContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CopySequence
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InnerHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InnerInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3LookupContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Middle
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3OperandCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3OuterInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Step
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3StepCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3StepContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3StepUse
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3StepWriters
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3ArithmeticFrame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3StepFrame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Readout.HoareLoop3AdderReadout
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Arithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3CopyState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3LookupArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3State
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableAgreement
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4CompareCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4FiveCalleeRows
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutGraphRetain
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointEndToEnd
import FormalRV.Audit.Gidney2025.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Inst
import FormalRV.Audit.Gidney2025.Semantic.Compilation.SpecText
import FormalRV.Shor.Program.Gidney2025ResidueDeviation
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareResidueWindowWord
import FormalRV.Audit.Gidney2025.Semantic.Composition.AccumulatorDeviation
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointAccumulator
import FormalRV.Audit.Gidney2025.Semantic.Composition.MaskedStateDistance
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopWordMass
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointMaskedState
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopQftKernel
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopAssumption2Faithful
import FormalRV.Audit.Gidney2025.Resource.Runtime.HierarchicalRuntime

/-!
# Build target `FormalRV.Targets.Gidney2025`

The Gidney 2025 paper audit: the modules of `FormalRV/Audit/Gidney2025` that `FormalRV.lean` listed before the target split of 2026-10-02,
plus the lane's compilation and validation tops, which no aggregator imported before.

Since 2026-10-10 it also builds the compilation and validation modules that the paper's Compilation README lists as
checked guarantees (`EndToEnd` through `PrintedSpec`, `SpecText`, `ArtifactMeetsSpecCT`) and its paper point, which no
aggregator imported before (docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, S5).

Since 2026-10-11 it also builds the derivation of the S2 repair's stage 6 (docs/design/GIDNEY2025_S2_REPAIR.md, §4c): the general
residue arithmetic `FormalRV.Shor.Program.Gidney2025Residue{CRT,Distance,Deviation}` (theorems T2 and T3) and the window residues
`Primes/HoareResidueWindowWord` (theorem T1, with `FormalRV.Shor.Witness.WindowProductWord`) and the accumulator word against the ideal word
`Composition/AccumulatorDeviation` (theorem T4 modulo `Primes/HoareResidueReconstruction.CrtUnits`) with its paper point
`Validation/PaperPointAccumulator` (T4 with no hypothesis left; `FormalRV.Shor.Witness.RSA2048Residue.Distinct`) and the masked state against
the ideal masked state `Composition/MaskedStateDistance` (theorem T5, with the cyclic intervals of `FormalRV.Shor.Program.Gidney2025ResidueInterval`)
and the program's success mass against the ideal word's under the program's own readout `Composition/TopWordMass` (theorem T6, with the readout
chain on any family `Composition/TopFamChain`, its completeness `Composition/TopFamComplete` and the root forms of the event bound
`FormalRV.QParamSpec.Basis.PureEventSqrt`) with the paper point of both `Validation/PaperPointMaskedState`, and the readout phase at full
precision `Composition/TopQftKernel` with `Readout/Fourier/QftReadPhaseKernel` (the exact part of theorem T7; finding S14 of the audit),
which no other aggregator imports. Theorem T9 (`Composition/TopAssumption2`, the paper's Assumption 2 on the ideal masked state and the
success mass it gives) and theorem T7 (`Composition/TopReadoutGap`, the readout gap from the parsed `requires`, over
`Readout/Fourier/QftReadPhaseBanded` and `FormalRV.QParamSpec.Basis.AdaptiveReadout`) are reached through `Composition/TopRow4`.
Theorem T8 (`Composition/TopAssumption2Faithful`: with no mask and no truncation the ideal masked mass is the Ekerå–Håstad
probability) is a check of the assumption's definition that no top theorem uses; it is built from here.

Build it with `lake build FormalRV.Targets.Gidney2025`. It is part of `FormalRV.Targets.All`, not of the default target.
-/
