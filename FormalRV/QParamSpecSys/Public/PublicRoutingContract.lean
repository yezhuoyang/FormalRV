import FormalRV.QParamSpecSys.CallMemory.CallMemory
import FormalRV.QParamSpecSys.Execution.Protocol

/-! The source-level meaning of `routing: local`. Direct instructions reuse the canonical
route predicate and transition. Child calls expose only their memory footprint: entry forgets
routes touching that footprint, and return supplies no route. No child body is inspected.
This is an additional encapsulation obligation, not a replacement physical protocol checker. -/
namespace FormalRV.QParamSpecSys.PublicRoutingContract
open FormalRV.System.SysProg Protocol CallMemory
set_option autoImplicit false

def forget (summary : Summary) (routes : List Route) : List Route :=
  routes.filter (fun route ↦ !route.keys.any summary.footprint.contains)

inductive Execution (timing : SysParams) (env : String → Nat) :
    List Route → List Event → List Route → Prop
  | nil (routes) : Execution timing env routes [] routes
  | primitive {routes events final op}
      (valid : routeOK env ⟨[], routes, 0⟩ op = true)
      (tail : Execution timing env (advance timing env ⟨[], routes, 0⟩ op).routes events final) :
      Execution timing env routes (.primitive op :: events) final
  | enter {routes events final id summary}
      (tail : Execution timing env (forget summary routes) events final) :
      Execution timing env routes (.enter id summary :: events) final
  | leave {routes events final id summary}
      (tail : Execution timing env routes events final) :
      Execution timing env routes (.leave id summary :: events) final

/-- Sequential proof composition uses the saved proofs; it evaluates no event list. -/
theorem Execution.append {timing : SysParams} {env : String → Nat}
    {before middle final : List Route} {first second : List Event}
    (front : Execution timing env before first middle)
    (back : Execution timing env middle second final) :
    Execution timing env before (first ++ second) final := by
  induction front with
  | nil => exact back
  | primitive valid _ ih => exact .primitive valid (ih back)
  | enter _ ih => exact .enter (ih back)
  | leave _ ih => exact .leave (ih back)

def Admitted (timing : SysParams) (env : String → Nat) (actions : List Action) : Prop :=
  ∃ final, Execution timing env [] (CallMemory.events env actions) final

/-- A call cannot export a hidden route to its caller. -/
theorem no_child_route {timing : SysParams} {env : String → Nat} {id : Nat}
    {summary : Summary} {final : List Route}
    (run : Execution timing env [] [.enter id summary, .leave id summary] final) :
    final = [] := by
  cases run with
  | enter tail => cases tail with
    | leave tail => cases tail; rfl

theorem child_route_cannot_authorize_gate {timing : SysParams} {env : String → Nat}
    {id : Nat} {summary : Summary} {op : SysOp} {gate : Nat} {final : List Route}
    (kind : op.kind = .gate2q gate) :
    ¬ Execution timing env []
      [.enter id summary, .leave id summary, .primitive op] final := by
  intro run
  cases run with
  | enter tail => cases tail with
    | leave tail => cases tail with
      | primitive valid _ => simp [routeOK, routeReady, forget, kind] at valid

#verify_clean Execution.append
#verify_clean no_child_route
#verify_clean child_route_cannot_authorize_gate
end FormalRV.QParamSpecSys.PublicRoutingContract
