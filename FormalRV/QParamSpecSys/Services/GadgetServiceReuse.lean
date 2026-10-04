import FormalRV.QParamSpecSys.Services.ServiceSweepAdmission

/-! Derive the canonical local service check from saved all-times bounds. Prefix reuse does not
change instruction weights, and zero-service claims require proof for every operation. -/
namespace FormalRV.QParamSpecSys.GadgetServiceReuse
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}

theorem prefix_load_le (weight : SysOp → Nat) (front rest : List SysOp) (time : Nat) :
    Laws.loadAt weight (traceWindows timing env front) time ≤
      Laws.loadAt weight (traceWindows timing env (front ++ rest)) time := by
  rw [GadgetServices.load_append]
  exact Nat.le_add_right _ _

theorem zero_load (weight : SysOp → Nat) (ops : List SysOp)
    (zero : ∀ op ∈ ops, weight op = 0) (time : Nat) :
    Laws.loadAt weight (traceWindows timing env ops) time = 0 := by
  apply List.sum_eq_zero
  intro value member
  obtain ⟨window, windowIn, rfl⟩ := List.mem_map.mp member
  obtain ⟨op, opIn, rfl⟩ := List.mem_map.mp (List.mem_filter.mp windowIn).1
  exact zero op opIn

theorem accepted {parent : Reservation} {ops : List SysOp}
    (interval : parent.startNs ≤ parent.finishNs)
    (windows : ops.all (fun op ↦ decide (parent.startNs ≤ op.startAt.toNs env ∧
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ parent.finishNs)) = true)
    (bounded : ∀ axis time, Laws.loadAt (weight timing env axis (extra := extra))
      (traceWindows timing env ops) time ≤ parent.profile.capacity axis) :
    GadgetServices.check timing env extra parent ops = true := by
  rw [← ServiceSweepAdmission.gadget_eq]
  simp only [ServiceSweepAdmission.gadget, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨interval, ?_⟩, ?_⟩
  · simpa only [traceWindows, List.all_map, Function.comp_def] using windows
  · apply List.all_eq_true.mpr
    intro axis _
    apply (ServiceSweep.check_iff _ _).mpr
    intro time
    rw [ServiceSweep.windows_load]
    exact bounded axis time

#verify_clean prefix_load_le
#verify_clean zero_load
#verify_clean accepted
end FormalRV.QParamSpecSys.GadgetServiceReuse
