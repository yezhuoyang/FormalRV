import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Semantic
import FormalRV.Audit.CainXu2026.Semantic.Composition.FrameInEnsures
import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactMeetsSpecCT
import FormalRV.Audit.CainXu2026.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.CainXu2026.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.CainXu2026.Semantic.Compilation.SpecText
import FormalRV.Audit.CainXu2026.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.CainXu2026.Resource.Runtime.HierarchicalRuntime

/-!
# Build target `FormalRV.Targets.CainXu2026`

The Cain-Xu 2026 paper audit: the modules of `FormalRV/Audit/CainXu2026` that `FormalRV.lean` listed before the target split of 2026-10-02.

Since 2026-10-10 it also builds the compilation and validation modules that the paper's Compilation README lists as
checked guarantees (`EndToEnd` through `PrintedSpec`, `SpecText`, `ArtifactMeetsSpecCT`) and its paper point, which no
aggregator imported before (docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, S5).

Build it with `lake build FormalRV.Targets.CainXu2026`. It is part of `FormalRV.Targets.All`, not of the default target.
-/
