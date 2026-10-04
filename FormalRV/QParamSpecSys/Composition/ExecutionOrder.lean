import FormalRV.QParamSpecSys.Composition.ExecutionComposition
import FormalRV.QParamSpecSys.Execution.InterleavingMerge

/-! Recover chronological order from a canonical execution proof. Local execution certificates
can therefore feed the existing stable interleaving constructor without another scheduling test.
-/
namespace FormalRV.QParamSpecSys.ExecutionOrder
open FormalRV.System.SysProg
set_option autoImplicit false

theorem lifetime {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Lifetimes.Ledger}
    (accepted : Lifetimes.run timing env ops before = some after) :
    LifetimeInterleaving.chronological env ops before.lastStart := by
  induction ops generalizing before with
  | nil => trivial
  | cons op rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      have valid := Lifetimes.step_valid first
      have clock : before.lastStart ≤ op.startAt.toNs env := by
        simp only [Lifetimes.validStep, Bool.and_eq_true, decide_eq_true_eq] at valid
        exact valid.1.1.1.1.2
      refine ⟨clock, ?_⟩
      have rest := ih tail
      simpa only [Lifetimes.step_eq_advance first, Lifetimes.advance] using rest

theorem merged {timing : SysParams} {env : String → Nat} {a b : List SysOp}
    {leftMemory rightMemory : Lifetimes.Ledger} {leftProtocol rightProtocol : Protocol.State}
    {leftBound rightBound : Nat}
    (left : ExecutionComposition.Certificate timing env a leftMemory leftProtocol leftBound)
    (right : ExecutionComposition.Certificate timing env b rightMemory rightProtocol rightBound)
    (clock : leftMemory.lastStart = rightMemory.lastStart) :
    LifetimeInterleaving.chronological env (InterleavingMerge.merge env a b)
      leftMemory.lastStart := by
  apply InterleavingMerge.merge_chronological
  · exact lifetime left.lifetime
  · rw [clock]
    exact lifetime right.lifetime

#verify_clean lifetime
#verify_clean merged
end FormalRV.QParamSpecSys.ExecutionOrder
