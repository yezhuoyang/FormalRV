import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Summary.ResourceProof
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Inst
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactMeetsSpecCT
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.SpecText
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.ArithmeticContractChecks
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.MultiPieceRegression
import FormalRV.Audit.GidneyEkera2021.Resource.Runtime.HierarchicalRuntime
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ReadoutSemantic
import FormalRV.Audit.GidneyEkera2021.Semantic.Composition.SemanticProof

/-!
# Build target `FormalRV.Targets.GidneyEkera2021`

The Gidney-Ekera 2021 paper audit: the modules of `FormalRV/Audit/GidneyEkera2021` that `FormalRV.lean` listed before the target split of 2026-10-02.

Since 2026-10-10 it also builds the compilation and validation modules that the paper's Compilation README lists as
checked guarantees (`EndToEnd` through `PrintedSpec`, `SpecText`, `ArtifactMeetsSpecCT`) and its paper point, which no
aggregator imported before (docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, S5).

Build it with `lake build FormalRV.Targets.GidneyEkera2021`. It is part of `FormalRV.Targets.All`, not of the default target.
-/
