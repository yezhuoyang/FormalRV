import FormalRV.QParamSpecSys.Composition.ClockTranslation
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Exact physical completion under a uniform epoch change. An empty physical trace still
ends at zero; call-return horizons are separate and must not be inferred from this theorem.
-/
namespace FormalRV.QParamSpecSys.ClockTranslation
open FormalRV.System.SysProg TextResourceAudit
set_option autoImplicit false

theorem completion (timing : SysParams) (env : String → Nat) (delta : Nat)
    (ops : List SysOp) (nonempty : ops ≠ []) :
    completionNs timing env (ops.map (operation env delta)) =
      completionNs timing env ops + delta := by
  induction ops with
  | nil => exact False.elim (nonempty rfl)
  | cons op ops ih =>
    cases ops with
    | nil =>
      simp [completionNs, operation, Time.toNs, nexpr_eval,
        Nat.add_comm, Nat.add_left_comm]
    | cons next rest =>
      have tail := ih (by simp)
      simp only [List.map_cons, completionNs] at tail ⊢
      simp only [operation, Time.toNs, nexpr_eval] at tail ⊢
      omega

#verify_clean completion
end FormalRV.QParamSpecSys.ClockTranslation
