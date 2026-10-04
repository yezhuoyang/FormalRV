import FormalRV.QParamSpecSys.Guarded.GuardedCallInterface
import FormalRV.QParamSpecSys.Execution.ProtocolHistory

/-! Caller route capabilities across an opaque gadget boundary.
Only a route whose entire bundle avoids the declared borrowed/private footprint is guaranteed
to survive. The callee's saved canonical protocol run supplies the actual post-state; its
internally created routes need not be exported. Ownership, clocks and capacity remain separate
obligations, discharged by the existing full VM resource certificate.
-/
namespace FormalRV.QParamSpecSys.OpaqueRouteBoundary
open FormalRV.System.SysProg Protocol ProtocolFraming GuardedCallInterface
set_option autoImplicit false

theorem invalidates_touched (env : String → Nat) (op : SysOp) :
    invalidates env op ⊆ LifetimeFrame.touched env op := by
  intro key member
  cases kind : op.kind <;>
    simp only [invalidates, LifetimeFrame.touched, LifetimeFrame.opened,
      Lifetimes.usedKeys, Lifetimes.allocationKeys, Lifetimes.releasedKeys,
      kind, List.mem_append, List.not_mem_nil] at member ⊢ <;> tauto

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat} {interface : Interface}
  {protocol : State} {events : List SystemInstrumentTrace.Event}

/-- Coverage is derived once from the existing complete gadget footprint proof. -/
theorem invalidates_reserved
    (implementation : Implementation timing env extra interface protocol events)
    (op : SysOp) (member : op ∈ implementation.body.ops) :
    invalidates env op ⊆ interface.footprint := by
  intro key invalidated
  exact touched_is_reserved implementation op member key
    (invalidates_touched env op invalidated)

/-- Every key in the old bundle must be disjoint, including members unused by the next gate. -/
theorem retained_route
    (implementation : Implementation timing env extra interface protocol events)
    (foreign : State) (route : Route) (member : route ∈ foreign.routes)
    (apart : ∀ key ∈ route.keys, key ∉ interface.footprint) :
    route ∈ (ProtocolHistory.retained env implementation.body.ops foreign).routes := by
  apply List.mem_filter.mpr
  refine ⟨member, List.all_eq_true.mpr ?_⟩
  intro op present
  have absent : route.keys.any (invalidates env op).contains = false := by
    simp only [List.any_eq_false, List.contains_iff_mem]
    intro key inRoute invalidated
    exact apart key inRoute (invalidates_reserved implementation op present invalidated)
  simp [absent]

/-- The local proof composes with actual caller history without replaying the callee body. -/
theorem run_with_history
    (implementation : Implementation timing env extra interface protocol events)
    (foreign : State)
    (records : ∀ op ∈ implementation.body.ops, ProtocolHistory.RecordsSeparate env foreign op) :
    run timing env implementation.body.ops (framed foreign protocol) =
      some (framed (ProtocolHistory.retained env implementation.body.ops foreign)
        implementation.body.execution.protocolAfter) :=
  ProtocolHistory.run_history implementation.body.execution.protocol records

/-- A surviving caller capability retains its original readiness time and complete bundle. -/
theorem caller_route_ready
    (implementation : Implementation timing env extra interface protocol events)
    (foreign : State)
    (records : ∀ op ∈ implementation.body.ops, ProtocolHistory.RecordsSeparate env foreign op)
    (route : Route) (member : route ∈ foreign.routes)
    (apart : ∀ key ∈ route.keys, key ∉ interface.footprint)
    (time : Nat) (ready : route.readyAt ≤ time) (keys : List Lifetimes.Key)
    (within : keys ⊆ route.keys) :
    ∃ after, run timing env implementation.body.ops (framed foreign protocol) = some after ∧
      routeReady after time keys = true := by
  refine ⟨_, run_with_history implementation foreign records, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨route, List.mem_append_left _ (retained_route implementation foreign route member apart),
    ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
  exact ⟨ready, fun key present ↦ within present⟩

#verify_clean invalidates_touched
#verify_clean invalidates_reserved
#verify_clean retained_route
#verify_clean run_with_history
#verify_clean caller_route_ready

end FormalRV.QParamSpecSys.OpaqueRouteBoundary
