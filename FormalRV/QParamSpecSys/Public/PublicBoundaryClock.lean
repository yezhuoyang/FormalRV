import FormalRV.QParamSpecSys.Public.PublicProtocolCoordinates
import FormalRV.QParamSpecSys.Public.PublicRoutingContract
import FormalRV.QParamSpecSys.CallLeases.CallMemoryClock

/-! Move public effects to a later entry time without replaying a gadget. This preserves
opaque child boundaries, local routing, returned ownership and decoded/pending records.
The record certificate rule below is explicitly restricted to gadgets with no record inputs.
-/
namespace FormalRV.QParamSpecSys.PublicBoundaryClock
open FormalRV.System.SysProg Protocol PublicProtocolContract
set_option autoImplicit false

private def identity : ResourceTransport.Renaming :=
  ResourceTransport.Renaming.ofIndices (fun _ i ↦ i) (fun _ i ↦ i)
    (fun _ ↦ Function.injective_id) (fun _ ↦ Function.injective_id)

private theorem state_identity (delta : Nat) (before : State) :
    PublicProtocolCoordinates.state identity delta before =
      ClockTranslation.protocol delta before := by
  unfold PublicProtocolCoordinates.state
  congr 1
  have records : ResourceTransport.record identity = id := by funext item; cases item; rfl
  have routes : ResourceTransport.route identity = id := by
    funext item
    simp [ResourceTransport.route, identity, ResourceTransport.Renaming.ofIndices]
  simp only [ResourceTransport.protocol, records, routes, List.map_id]

theorem returned {declaration : GadgetInterfaceSpec.Declaration} {env : String → Nat}
    {finish : Nat} {before after : State}
    (saved : Return declaration env finish before after) (delta : Nat) :
    Return declaration env (finish + delta)
      (ClockTranslation.protocol delta before) (ClockTranslation.protocol delta after) := by
  have moved := PublicProtocolCoordinates.returned identity delta saved
    (actual := declaration) (toEnv := env)
    (by simp [identity, ResourceTransport.Renaming.ofIndices])
    (by simp [identity, ResourceTransport.Renaming.ofIndices])
    (by simp [identity, ResourceTransport.Renaming.ofIndices])
    (by simp [identity, ResourceTransport.Renaming.ofIndices])
  simpa only [state_identity] using moved

/-- The saved universal local rule supplies an inhabited empty-record entry; its one
saved run is shifted and framed for every caller. No protocol interpreter is evaluated. -/
noncomputable def closed_protocol {declaration : GadgetInterfaceSpec.Declaration}
    {timing : SysParams} {env : String → Nat} {start finish : Nat} {ops : List SysOp}
    (saved : Certificate declaration timing env start finish ops)
    (noInputs : declaration.reads = []) (nonempty : ops ≠ []) (delta : Nat) :
    Certificate declaration timing env (start + delta) (finish + delta)
      (ops.map (ClockTranslation.operation env delta)) := by
  have entry : Entry declaration env start ⟨[], [], start⟩ := by
    refine ⟨?_, by simp, ?_, Nat.le_refl _⟩
    · simp [inputs, noInputs, recordKeys]
    · intro key member
      have present := saved.wellFormed.controls member
      simp [inputs, noInputs, recordKeys] at present
  obtain ⟨after, ran, post⟩ := saved.localRule _ entry
  apply ofClosedRun saved.wellFormed noInputs
  · intro op member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact saved.coverage original present
  · rw [PublicProtocolCoordinates.decoded_clock]
    exact saved.decodesExact
  · intro empty
    apply nonempty
    apply List.eq_nil_of_length_eq_zero
    simpa only [List.length_map, List.length_nil] using congrArg List.length empty
  · change Protocol.run timing env _
        (ClockTranslation.protocol delta ⟨[], [], start⟩) = _
    rw [ClockTranslation.protocol_run, ran]
    rfl
  · exact returned post delta

theorem forget (delta : Nat) (summary : CallMemory.Summary) (routes : List Route) :
    PublicRoutingContract.forget (ClockTranslation.frameSummary delta summary)
      (routes.map (ClockTranslation.route delta)) =
        (PublicRoutingContract.forget summary routes).map (ClockTranslation.route delta) := by
  simp only [PublicRoutingContract.forget, List.filter_map, ClockTranslation.route,
    ClockTranslation.frameSummary, CallMemory.Summary.footprint, Function.comp_def]

theorem routing_execution {timing : SysParams} {env : String → Nat}
    {before after : List Route} {events : List CallMemory.Event}
    (saved : PublicRoutingContract.Execution timing env before events after) (delta : Nat) :
    PublicRoutingContract.Execution timing env (before.map (ClockTranslation.route delta))
      (events.map (ClockTranslation.frameEvent env delta))
      (after.map (ClockTranslation.route delta)) := by
  induction saved with
  | nil => exact .nil _
  | @primitive routes events final op valid tail ih =>
      apply PublicRoutingContract.Execution.primitive
      · cases kind : op.kind <;>
          simp_all [routeOK, ClockTranslation.operation, ClockTranslation.route,
            routeReady, Time.toNs, nexpr_eval]
      · have equation := congrArg State.routes
          (ClockTranslation.protocol_advance timing env delta ⟨[], routes, 0⟩ op)
        have equal : (advance timing env ⟨[], routes.map (ClockTranslation.route delta), 0⟩
            (ClockTranslation.operation env delta op)).routes =
            (advance timing env ⟨[], routes, 0⟩ op).routes.map (ClockTranslation.route delta) := by
          simpa only [ClockTranslation.protocol, List.map_nil, advance] using equation
        rw [equal]
        exact ih
  | enter tail ih =>
      apply PublicRoutingContract.Execution.enter
      rw [forget]
      exact ih
  | leave tail ih => exact .leave ih

theorem routing {timing : SysParams} {env : String → Nat} {actions : List CallMemory.Action}
    (saved : PublicRoutingContract.Admitted timing env actions) (delta : Nat) :
    PublicRoutingContract.Admitted timing env (actions.map (CallMemoryClock.action env delta)) := by
  obtain ⟨final, run⟩ := saved
  refine ⟨final.map (ClockTranslation.route delta), ?_⟩
  rw [CallMemoryClock.events_shift]
  exact routing_execution run delta

theorem memory {declaration : GadgetInterfaceSpec.Declaration} {env : String → Nat}
    {summary : CallMemory.Summary} (saved : GadgetInterfaceSpec.Matches declaration env summary)
    (delta : Nat) :
    GadgetInterfaceSpec.Matches declaration env (ClockTranslation.frameSummary delta summary) := by
  refine ⟨saved.borrows, saved.privateSites, ?_, saved.privateQubits⟩
  simpa only [ClockTranslation.frameSummary, List.map_map, ClockTranslation.lease,
    Function.comp_def] using saved.returns

#verify_clean returned
#verify_clean closed_protocol
#verify_clean forget
#verify_clean routing_execution
#verify_clean routing
#verify_clean memory
end FormalRV.QParamSpecSys.PublicBoundaryClock
