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

The Cain-Xu 2026 paper audit: the modules of `FormalRV/Audit/CainXu2026`.

It also builds the compilation and validation modules that the paper's Compilation README lists as checked guarantees
(`EndToEnd` through `PrintedSpec`, `SpecText`, `ArtifactMeetsSpecCT`) and its paper point, which no other aggregator
imports.

Build it with `lake build FormalRV.Targets.CainXu2026`. It is part of `FormalRV.Targets.All`, not of the default target.
-/
