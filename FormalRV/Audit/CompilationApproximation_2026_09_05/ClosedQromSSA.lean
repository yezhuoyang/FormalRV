import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromResources
import FormalRV.QParamSpecPPM.ScopedSSAConditions

/-! Zero-origin ancilla uniqueness and the explicit source-record origin for the saved
non-base QROM. Internal m identities are freshened by ToCirc and are not conflated with the
call-local names inspected here. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSSA

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM ClosedQromData ClosedQromGenerated

theorem ancilla_conditions (env : VarEnv) (ae : ArrEnv) :
    SSAReservation.conditions .anc env ae 0 cached_targetOut := by
  qppm_solve_scoped_ssa

theorem ancilla_ssa (env : VarEnv) (ae : ArrEnv) :
    (SSAReservation.writes .anc env ae cached_targetOut).Nodup ∧
      ∀ a ∈ SSAReservation.writes .anc env ae cached_targetOut,
        a < 6 * (.var "W" : GExpr).eval env ae + 39 := by
  have h := SSAReservation.conditions_sound .anc cached_targetOut env ae 0
    (ancilla_conditions env ae)
  rw [ClosedQromResources.ancilla_width] at h
  exact ⟨h.1, fun a ha ↦ by simpa using (h.2 a ha).2⟩

theorem classical_conditions (env : VarEnv) (ae : ArrEnv) :
    SSAReservation.conditions .c env ae ((.var "cb" : GExpr).eval env ae)
      cached_targetOut := by
  qppm_solve_scoped_ssa

theorem classical_ssa (env : VarEnv) (ae : ArrEnv) :
    SSAReservation.Within ((.var "cb" : GExpr).eval env ae) 1
      (SSAReservation.writes .c env ae cached_targetOut) := by
  have h := SSAReservation.conditions_sound .c cached_targetOut env ae _
    (classical_conditions env ae)
  rwa [ClosedQromResources.classical_width] at h

theorem ancilla_capacity (dim W : Nat) (ae : ArrEnv) :
    (context dim W ae).ab.eval (parameters W) ae +
      (SSAReservation.width .anc cached_targetOut).eval (parameters W) ae ≤
        (context dim W ae).mb.eval (parameters W) ae := by
  rw [ClosedQromResources.ancilla_width]
  simp [context, parameters, nexpr_eval]
  omega

#verify_clean ancilla_conditions
#verify_clean ancilla_ssa
#verify_clean classical_conditions
#verify_clean classical_ssa
#verify_clean ancilla_capacity

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSSA

