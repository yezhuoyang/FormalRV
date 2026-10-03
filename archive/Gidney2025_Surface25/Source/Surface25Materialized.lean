import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25Trace
import FormalRV.QParamSpecSys.MaterializeCompleteness

/-! Bind the saved declarative trace to the existing executable source materializer.
The concrete source already carries the compiler's optimized times; no retiming is done here. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Materialized
open FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem executable : ∃ traversalFuel,
    Materialize.materialize traversalFuel program.witness program.gadgets program.body =
      some Surface25Trace.ops :=
  MaterializeCompleteness.executable Surface25Trace.source (by decide +kernel)

/-- Proof-only traversal fuel, supplied by the saved expansion's completeness theorem. -/
noncomputable def traversalFuel : Nat := Classical.choose executable

theorem exact : Materialize.materialize traversalFuel program.witness program.gadgets program.body =
    some Surface25Trace.ops := Classical.choose_spec executable

#verify_clean executable
#verify_clean exact
end FormalRV.Audit.SystemPaperInputs.Surface25Materialized
