import FormalRV.QParamSpecPPM.ScopedProgramBranches

/-! Actual allocator controls for parameter branches. Both arms deliberately use local `m[0]`.
Their physical records must differ, neither local binding may escape, and an incoming binding
with the same spelling must survive. The parameter guard is not evaluated to choose a layout. -/

set_option autoImplicit false

namespace FormalRV.Audit.ScopedBranchAllocation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc

def guard : GPred := .nonzero (.var "choose")
def leftAxis : List PFactorS := [⟨.lit 0, .z, .q⟩]
def rightAxis : List PFactorS := [⟨.lit 1, .z, .q⟩]
def localRecord : CSite := ⟨.lit 0, .m⟩
def branch : QParamPPMAST :=
  .ite guard (.measP leftAxis localRecord) (.measP rightAxis localRecord)

theorem distinct_record_layout (ab mb ma off base : GExpr) (cm : CMap) :
    allocCircAt ab mb ma off base cm branch = some (
      .ite guard (measPCircAtWire ab off ma leftAxis (.add mb base))
        (measPCircAtWire ab off ma rightAxis (.add mb (.add base (.lit 1)))),
      .add (.add base (.lit 1)) (.lit 1), cm) := rfl

theorem physical_records_differ (mb base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (.add mb base : GExpr).eval env ae ≠
      (.add mb (.add base (.lit 1)) : GExpr).eval env ae := by
  simp only [nexpr_eval]
  omega

theorem branch_local_record_cannot_escape (ab mb ma off base : GExpr) :
    allocCircAt ab mb ma off base [] (.app branch (.cond localRecord .nop)) = none := rfl

theorem incoming_binding_restored (ab mb ma off base : GExpr) :
    (allocCircAt ab mb ma off base [(.lit 0, .lit 42)] branch).map
      (fun r ↦ r.2.2.find? (fun entry ↦ entry.1 == localRecord.idx)) =
        some (some (.lit 0, .lit 42)) := rfl

#verify_clean distinct_record_layout
#verify_clean physical_records_differ
#verify_clean branch_local_record_cannot_escape
#verify_clean incoming_binding_restored

end FormalRV.Audit.ScopedBranchAllocation
