import FormalRV.QParamSpecSys.Public.PublicRoutingFromProtocol
import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly

/-! Compose routing proofs over opaque child calls. Memory phase rules supply
canonical event order; calls invalidate routes and never export private routes. -/
namespace FormalRV.QParamSpecSys.PublicRoutingComposition
open FormalRV.System.SysProg Protocol PublicRoutingContract
set_option autoImplicit false

theorem primitive {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Protocol.State} (saved : Protocol.run timing env ops before = some after)
    (ordered : CallLifetimeContract.ordered env ops = ops) :
    Execution timing env before.routes
      (CallMemory.events env (ops.map CallMemory.Action.primitive)) after.routes := by
  rw [PrimitiveCallMemory.events_primitives, ordered]
  exact PublicRoutingFromProtocol.execution (Protocol.run_sound saved)

theorem rename {timing : SysParams} {env : String → Nat} {before after : List Route}
    {events : List CallMemory.Event} (saved : Execution timing env before events after)
    (f : Nat → Nat) :
    Execution timing env before (events.map (CallMemoryIds.event f)) after := by
  induction saved with
  | nil => exact .nil _
  | primitive valid _ ih => exact .primitive valid ih
  | enter _ ih => exact .enter ih
  | leave _ ih => exact .leave ih

/-- Passive direct instructions need no incoming route; opaque calls may invalidate
any routes they own. This rule permits no two-qubit gate justified by a child route. -/
theorem passive_events (timing : SysParams) (env : String → Nat) (events : List CallMemory.Event)
    (safe : ∀ op, CallMemory.Event.primitive op ∈ events →
      ∀ routes, routeOK env ⟨[], routes, 0⟩ op = true) (routes : List Route) :
    ∃ final, Execution timing env routes events final := by
  induction events generalizing routes with
  | nil => exact ⟨routes, .nil _⟩
  | cons event rest ih =>
    have next := ih (fun op member ↦ safe op (List.mem_cons_of_mem _ member))
    cases event with
    | primitive op =>
      obtain ⟨final, tail⟩ := next (advance timing env ⟨[], routes, 0⟩ op).routes
      exact ⟨final, .primitive (safe op (List.mem_cons_self) routes) tail⟩
    | enter id summary =>
      obtain ⟨final, tail⟩ := next (forget summary routes)
      exact ⟨final, .enter tail⟩
    | leave id summary =>
      obtain ⟨final, tail⟩ := next routes
      exact ⟨final, .leave tail⟩

theorem primitive_member {env : String → Nat} {actions : List CallMemory.Action} {op : SysOp}
    (member : CallMemory.Event.primitive op ∈ CallMemory.events env actions) :
    CallMemory.Action.primitive op ∈ actions := by
  have present := (CallMemory.events_perm env actions).mem_iff.mp member
  obtain ⟨⟨action, id⟩, position, item⟩ := List.mem_flatMap.mp present
  have actionMember : action ∈ actions := by
    have : action ∈ actions.zipIdx.map Prod.fst := List.mem_map.mpr ⟨(action, id), position, rfl⟩
    simpa only [List.zipIdx_map_fst] using this
  cases action with
  | primitive actual =>
    have same : op = actual := by simpa only [List.mem_singleton, CallMemory.Event.primitive.injEq] using item
    exact same.symm ▸ actionMember
  | call summary => simp at item

theorem passive (timing : SysParams) (env : String → Nat) (actions : List CallMemory.Action)
    (safe : ∀ op, CallMemory.Action.primitive op ∈ actions →
      ∀ routes, routeOK env ⟨[], routes, 0⟩ op = true) (routes : List Route) :
    ∃ final, Execution timing env routes (CallMemory.events env actions) final :=
  passive_events timing env _ (fun op member ↦ safe op (primitive_member member)) routes

#verify_clean primitive
#verify_clean rename
#verify_clean passive_events
#verify_clean primitive_member
#verify_clean passive
end FormalRV.QParamSpecSys.PublicRoutingComposition
