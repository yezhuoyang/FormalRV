import FormalRV.Audit.Textbook.Semantic.Composition.Proof
import FormalRV.Audit.Textbook.Semantic.Composition.RowClose
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
import FormalRV.Audit.Textbook.Semantic.Composition.ControlMatrixLift
import FormalRV.Audit.Textbook.Semantic.Overview
import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.Layers
import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.LeafPPM
import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.Papers
import FormalRV.Audit.Textbook.Resource.Logical.ErrorBudget.Shots
import FormalRV.Audit.Textbook.Semantic.Compilation.SpecText
import FormalRV.Audit.Textbook.Semantic.Compilation.PrintedRow
import FormalRV.Audit.Textbook.Semantic.Compilation.EndpointCT
import FormalRV.Audit.Textbook.Semantic.Compilation.Admission.Top
import FormalRV.Audit.Textbook.Semantic.Compilation.ControlElimination.Top
import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactMeetsPrintedSpec
import FormalRV.Audit.Textbook.Resource.Logical.ErrorBudget.ShotsOfTheStage
import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.TimeFloors
import FormalRV.Audit.Textbook.Resource.Runtime.HierarchicalRuntime

/-!
# Build target `FormalRV.Targets.Textbook`

The textbook Shor audit: the modules of `FormalRV/Audit/Textbook` that `FormalRV.lean` listed before the target split of 2026-10-02.

Build it with `lake build FormalRV.Targets.Textbook`. It is part of `FormalRV.Targets.All`, not of the default target.
-/
