import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSSA
import FormalRV.QParamSpecPPM.AllocatorRecordAdmission

/-! The independently parsed, scoped Lookup target uses the shared allocator theorem.
There is no private-record view, no expanded-circuit SSA proof and no private SSA premise.
This invocation remains depth one; its width and table entries are arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.AutomaticQromRecords

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM ClosedQromData ClosedQromGenerated ClosedQromResources

theorem layout (origin : Nat) :
    AllocatorRecordLayout.check (.add (.lit origin) (.lit 0)) cached_targetOut = true := by
  qppm_kernel_rfl

theorem records (dim W : Nat) (ae : ArrEnv) :
    (CircuitRecordSSA.writes (parameters W) ae (allocation dim W ae).1).Nodup ∧
      ∀ r ∈ CircuitRecordSSA.writes (parameters W) ae (allocation dim W ae).1,
        r < (context dim W ae).M := by
  apply AllocatorRecordAdmission.admitted (context dim W ae).ab (context dim W ae).mb
    (context dim W ae).ma cached_targetOut (allocation dim W ae).1
    (allocation dim W ae).2.1 (allocation dim W ae).2.2 (parameters W) ae
    ((.var "cb" : GExpr).eval (parameters W) ae) (context dim W ae).M
    (allocation_pin dim W ae) (layout _) (ClosedQromSSA.classical_conditions _ _)
  · rw [classical_width]
    simp [context, parameters, nexpr_eval]
  · rw [record_width]
    simp [context, parameters, nexpr_eval]
    omega

#verify_clean layout
#verify_clean records

end FormalRV.Audit.CompilationApproximation_2026_09_05.AutomaticQromRecords
