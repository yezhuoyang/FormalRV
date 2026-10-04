import FormalRV.QParamSpecSys.Public.PublicRoutingContract
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory

/-! A primitive gadget reuses its saved protocol proof for `routing: local`. The conversion
is by induction on the checked derivation, not by evaluating the gadget's instructions again.
It applies only to primitive actions; opaque children still require their own call boundary. -/
namespace FormalRV.QParamSpecSys.PublicRoutingFromProtocol
open FormalRV.System.SysProg
set_option autoImplicit false

theorem execution {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Protocol.State} (saved : Protocol.Execution timing env before ops after) :
    PublicRoutingContract.Execution timing env before.routes
      (ops.map CallMemory.Event.primitive) after.routes := by
  induction saved with
  | nil state => exact .nil state.routes
  | @cons state final op rest valid tail ih =>
      have route : Protocol.routeOK env state op = true := by
        simp only [Protocol.validStep, Bool.and_eq_true] at valid
        exact valid.1.1
      apply PublicRoutingContract.Execution.primitive
      · simpa only [Protocol.routeOK, Protocol.routeReady] using route
      · simpa only [Protocol.advance] using ih

/-- Chronology comes from the existing certificate. Neither sorting nor protocol execution
is recomputed when this theorem is applied to a large saved leaf. -/
theorem admitted {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Protocol.State}
    (saved : Protocol.run timing env ops before = some after)
    (entry : before.routes = []) (ordered : CallLifetimeContract.ordered env ops = ops) :
    PublicRoutingContract.Admitted timing env (ops.map CallMemory.Action.primitive) := by
  refine ⟨after.routes, ?_⟩
  rw [PrimitiveCallMemory.events_primitives, ordered, ← entry]
  exact execution (Protocol.run_sound saved)

#verify_clean execution
#verify_clean admitted
end FormalRV.QParamSpecSys.PublicRoutingFromProtocol
