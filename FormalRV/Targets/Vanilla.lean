import FormalRV.Audit.Vanilla.Semantic.Overview
import FormalRV.Audit.Vanilla.Resource.Logical.SystemBounds.Layers
import FormalRV.Audit.Vanilla.Resource.Logical.SystemBounds.LeafPPM
import FormalRV.Audit.Vanilla.Resource.Logical.SystemBounds.Papers
import FormalRV.Audit.Vanilla.Resource.Logical.ErrorBudget.Shots
import FormalRV.Audit.Vanilla.Semantic.Compilation.SpecText
import FormalRV.Audit.Vanilla.Semantic.Compilation.PrintedRow
import FormalRV.Audit.Vanilla.Semantic.Compilation.EndpointCT
import FormalRV.Audit.Vanilla.Semantic.Compilation.Admission.Top
import FormalRV.Audit.Vanilla.Semantic.Compilation.ControlElimination.Top
import FormalRV.Audit.Vanilla.Semantic.Compilation.ArtifactMeetsPrintedSpec
import FormalRV.Audit.Vanilla.Resource.Logical.ErrorBudget.ShotsOfTheStage
import FormalRV.Audit.Vanilla.Resource.Logical.SystemBounds.TimeFloors

/-!
# Build target `FormalRV.Targets.Vanilla`

The vanilla Shor audit: the modules of `FormalRV/Audit/Vanilla` that `FormalRV.lean` listed before the target split of 2026-10-02.

Build it with `lake build FormalRV.Targets.Vanilla`. It is part of `FormalRV.Targets.All`, not of the default target.
-/
