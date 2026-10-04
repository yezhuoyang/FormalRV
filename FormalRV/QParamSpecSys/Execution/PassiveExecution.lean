import FormalRV.QParamSpecSys.Execution.LifetimePassiveSuffix

/-! Admit a quantum-passive instruction without replaying a saved memory execution.
Canonical shape, positive duration and chronology remain required. Protocol and shared-service
admission are independent obligations; in particular, this rule alone cannot admit a decoder. -/
namespace FormalRV.QParamSpecSys.PassiveExecution
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

theorem step {timing : SysParams} {env : String → Nat} {before : Ledger} {op : SysOp}
    (healthy : before.live.length ≤ before.peak)
    (empty : LifetimePassiveSuffix.emptyFootprint env op)
    (shape : shapeOK env op = true) (positive : 0 < opHoldNsAt timing env op.kind)
    (clock : before.lastStart ≤ op.startAt.toNs env) :
    Lifetimes.step timing env before op = some {before with lastStart := op.startAt.toNs env} := by
  obtain ⟨alloc, work, used, released⟩ := empty
  have valid : validStep timing env before op = true := by
    simp only [validStep, shape, alloc, work, used, released, List.nil_append, List.all_nil,
      unique, List.nodup_nil, decide_true, clock, Bool.true_and]
    cases kind : op.kind <;> simp_all
  simp [Lifetimes.step, valid, advance, alloc, work, used, released, Nat.max_eq_left healthy]

#verify_clean step
end FormalRV.QParamSpecSys.PassiveExecution
