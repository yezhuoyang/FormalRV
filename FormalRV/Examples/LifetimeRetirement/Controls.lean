import FormalRV.Examples.LifetimeRetirement.Proofs

/-! Counterexamples showing why retirement requires historical SSA and private ownership. -/

namespace FormalRV.Examples.LifetimeRetirement.Controls

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Examples.SystemAudit.reuse (timing)

private def env : String → Nat := fun _ ↦ 0

private def allocate (time : Nat) : SysOp :=
  { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)]
    startAt := ⟨.lit time, .ns⟩ }

private def release (time : Nat) : SysOp :=
  { kind := .releaseAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)]
    startAt := ⟨.lit time, .ns⟩ }

private def gate (time : Nat) : SysOp :=
  { kind := .gate1q 0, qubits := [Site.ancAt (.lit 0)], startAt := ⟨.lit time, .ns⟩ }

private def recycled : List SysOp :=
  [allocate 0, release 1000, allocate 1000, gate 2000, release 2100]

theorem lifetime_alone_allows_recycled_name :
    (Lifetimes.run timing env recycled (Lifetimes.initial [])).isSome = true := by decide +kernel

theorem historical_ssa_refuses_recycled_name :
    WholeTraceSSA.check env recycled = false := by
  have duplicate : ¬ (WholeTraceSSA.allocations env recycled).Nodup := by decide +kernel
  cases checked : WholeTraceSSA.check env recycled with
  | false => rfl
  | true => exact False.elim (duplicate (WholeTraceSSA.all_allocations_unique checked))

theorem recycling_invalidates_retirement :
    ¬ (∀ op ∈ recycled.drop 2, (.anc, 0) ∉ LifetimeFrame.touched env op) := by decide +kernel

private def borrowed : List SysOp :=
  [release 0, allocate 0, gate 1000, release 1100]

/-- Local allocation history does not include caller inputs: private separation is necessary. -/
theorem borrowed_input_is_not_private :
    (Lifetimes.run timing env borrowed (Lifetimes.initial [(.anc, 0)])).isSome = true ∧
      WholeTraceSSA.check env borrowed = true ∧
      (.anc, 0) ∈ PoolRealization.liveKeys (Lifetimes.initial [(.anc, 0)]) ∧
      ¬ (∀ op ∈ borrowed.drop 1, (.anc, 0) ∉ LifetimeFrame.touched env op) := by decide +kernel

theorem use_after_release_refused :
    Lifetimes.run timing env [allocate 0, release 1000, gate 1000]
      (Lifetimes.initial []) = none := by decide +kernel

#verify_clean lifetime_alone_allows_recycled_name
#verify_clean historical_ssa_refuses_recycled_name
#verify_clean recycling_invalidates_retirement
#verify_clean borrowed_input_is_not_private
#verify_clean use_after_release_refused

end FormalRV.Examples.LifetimeRetirement.Controls
