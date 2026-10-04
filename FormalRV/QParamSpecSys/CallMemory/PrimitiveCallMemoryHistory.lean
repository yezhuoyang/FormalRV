import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory
import FormalRV.QParamSpecSys.CallMemory.CallMemoryHistory

/-! Reuse a saved primitive phase between opaque calls. A previous call may have raised the
reserved-memory peak above the outside physical peak. Both histories survive the phase, and
the incoming allocation and readiness are used exactly, without resetting the caller. -/
namespace FormalRV.QParamSpecSys.PrimitiveCallMemoryHistory
open FormalRV.System.SysProg
set_option autoImplicit false

theorem run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before : CallMemory.State} {after : Lifetimes.Ledger}
    (closed : before.frames = []) (history : before.outside.peak ≤ before.peak)
    (saved : Lifetimes.run timing env ops before.outside = some after) :
    CallMemory.run timing env (ops.map CallMemory.Event.primitive) before =
      some ⟨after, [], max before.peak after.peak⟩ := by
  have initial : CallMemoryHistory.remembering 0 before.peak
      (PrimitiveCallMemory.state before.outside) = before := by
    cases before
    simp_all [CallMemoryHistory.remembering, PrimitiveCallMemory.state,
      LifetimeFraming.remembering]
  rw [← initial, CallMemoryHistory.run_remembering, PrimitiveCallMemory.run saved]
  simp [CallMemoryHistory.remembering, PrimitiveCallMemory.state, LifetimeFraming.remembering]
  omega

theorem final_peak {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before result : CallMemory.State} {after : Lifetimes.Ledger}
    (closed : before.frames = []) (history : before.outside.peak ≤ before.peak)
    (saved : Lifetimes.run timing env ops before.outside = some after)
    (accepted : CallMemory.run timing env (ops.map CallMemory.Event.primitive) before =
      some result) : result.peak = max before.peak after.peak :=
  congrArg CallMemory.State.peak (Option.some.inj (accepted.symm.trans (run closed history saved)))

#verify_clean run
#verify_clean final_peak
end FormalRV.QParamSpecSys.PrimitiveCallMemoryHistory
