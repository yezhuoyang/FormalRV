import FormalRV.Audit.Semantic.Shared.Composition.CompositionRuleHasTeeth
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.ExpMeasureOutcomes
import FormalRV.Audit.Semantic.Shared.Composition.PlacementFixesRecords
import FormalRV.Audit.Semantic.Shared.Composition.PlacementOnSpecBands
import FormalRV.Audit.Semantic.Shared.Composition.RecursiveDefinesAndFuel
import FormalRV.Audit.Semantic.Shared.Composition.SpecLinesThatBindNothing
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.Audit.Semantic.Shared.Composition.SpecSatWeld
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.UniformOutcomes
import FormalRV.Audit.Semantic.Shared.Composition.Hoare

/-!
# Build target `FormalRV.Targets.AuditShared`

Cross-paper audit statements (`FormalRV/Audit/Semantic`): shared Hoare composition and readout outcomes. It imports all three papers.

Build it with `lake build FormalRV.Targets.AuditShared`. It is part of `FormalRV.Targets.All`, not of the default target.
-/
