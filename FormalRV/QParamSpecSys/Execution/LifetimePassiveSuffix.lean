import FormalRV.QParamSpecSys.Execution.Lifetimes

/-! Recover a local physical-memory run from an already proved run followed by services that
do not touch any quantum lease. The recovered ledger is concrete: reuse its live leases and
historical peak, and restore the prefix's exact clock. Decoder capacity, record dependencies and
latency remain in the service/protocol proofs; this theorem only factors the memory execution. -/
namespace FormalRV.QParamSpecSys.LifetimePassiveSuffix
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

def emptyFootprint (env : String → Nat) (op : SysOp) : Prop :=
  allocationKeys env op = [] ∧ workspaceKeys env op = [] ∧
    usedKeys env op = [] ∧ releasedKeys env op = []

instance (env : String → Nat) (op : SysOp) : Decidable (emptyFootprint env op) :=
  inferInstanceAs (Decidable (allocationKeys env op = [] ∧ workspaceKeys env op = [] ∧
    usedKeys env op = [] ∧ releasedKeys env op = []))

def clockAfter (env : String → Nat) (ops : List SysOp) (clock : Nat) : Nat :=
  ops.foldl (fun _ op ↦ op.startAt.toNs env) clock

theorem step_clock {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} (accepted : step timing env before op = some after) :
    after.lastStart = op.startAt.toNs env := by
  rw [step_eq_advance accepted]
  rfl

theorem run_clock {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp} (accepted : run timing env ops before = some after) :
    after.lastStart = clockAfter env ops before.lastStart := by
  induction ops generalizing before with
  | nil => cases Option.some.inj accepted; rfl
  | cons op rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      simpa only [clockAfter, List.foldl_cons, step_clock first] using ih tail

theorem step_preserves {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp}
    (healthy : before.live.length ≤ before.peak)
    (empty : emptyFootprint env op) (accepted : step timing env before op = some after) :
    after.live = before.live ∧ after.peak = before.peak := by
  obtain ⟨alloc, workspace, used, released⟩ := empty
  rw [step_eq_advance accepted]
  simp [advance, alloc, workspace, used, released, Nat.max_eq_left healthy]

theorem run_preserves {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp}
    (healthy : before.live.length ≤ before.peak)
    (empty : ∀ op ∈ ops, emptyFootprint env op)
    (accepted : run timing env ops before = some after) :
    after.live = before.live ∧ after.peak = before.peak := by
  induction ops generalizing before with
  | nil => cases Option.some.inj accepted; exact ⟨rfl, rfl⟩
  | cons op rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨live, peak⟩ := step_preserves healthy (empty op (by simp)) first
      obtain ⟨tailLive, tailPeak⟩ := ih (step_live_le_peak first)
        (fun item member ↦ empty item (by simp [member])) tail
      exact ⟨tailLive.trans live, tailPeak.trans peak⟩

/-- No replay or noncomputable choice of an intermediate ledger is needed. -/
theorem recover_prefix {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {front rest : List SysOp}
    (healthy : before.live.length ≤ before.peak)
    (empty : ∀ op ∈ rest, emptyFootprint env op)
    (accepted : run timing env (front ++ rest) before = some after) :
    run timing env front before =
      some { after with lastStart := clockAfter env front before.lastStart } := by
  rw [run_append] at accepted
  obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
  have same := run_preserves (run_live_le_peak healthy first) empty tail
  have clock := run_clock first
  have ledger : middle = { after with lastStart := clockAfter env front before.lastStart } := by
    cases middle
    cases after
    simp only [Ledger.mk.injEq] at same clock ⊢
    exact ⟨same.1.symm, same.2.symm, clock⟩
  simpa only [ledger] using first

#verify_clean step_clock
#verify_clean run_clock
#verify_clean step_preserves
#verify_clean run_preserves
#verify_clean recover_prefix
end FormalRV.QParamSpecSys.LifetimePassiveSuffix
