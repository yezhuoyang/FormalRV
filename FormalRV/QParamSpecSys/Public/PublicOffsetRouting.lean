import FormalRV.QParamSpecSys.Public.PublicRoutingContract
import FormalRV.QParamSpecSys.Relocation.RegisterOffset
import FormalRV.QParamSpecSys.CallMemory.ActionTransport

/-! Local routing survives injective identity transport, including invalidation at
opaque child entry. Child routes remain private and cannot license a caller's gate. -/
namespace FormalRV.QParamSpecSys.PublicOffsetRouting
open FormalRV.System.SysProg Protocol PublicRoutingContract
set_option autoImplicit false

theorem forget (rho : IdentityTransport.Renaming) (summary : CallMemory.Summary)
    (routes : List Route) :
    PublicRoutingContract.forget (IdentityTransport.frameSummary rho summary)
      (routes.map (IdentityTransport.route rho)) =
      (PublicRoutingContract.forget summary routes).map (IdentityTransport.route rho) := by
  simp only [PublicRoutingContract.forget, IdentityTransport.footprint, List.filter_map,
    Function.comp_def, IdentityTransport.route, List.any_map, IdentityTransport.qubit_contains]

theorem execution (rho : IdentityTransport.Renaming) {timing : SysParams}
    {fromEnv toEnv : String → Nat} {before after : List Route}
    {sources targets : List CallMemory.Event}
    (images : List.Forall₂ (IdentityTransport.EventImage rho fromEnv toEnv) sources targets)
    (saved : Execution timing fromEnv before sources after) :
    Execution timing toEnv (before.map (IdentityTransport.route rho)) targets
      (after.map (IdentityTransport.route rho)) := by
  induction saved generalizing targets with
  | nil => cases images; exact .nil _
  | @primitive routes events final op valid tail ih =>
      cases images with
      | @cons _ target _ targets image rest =>
        cases target <;> simp only [IdentityTransport.EventImage] at image
        all_goals try contradiction
        rename_i actual
        apply Execution.primitive
        · cases kind : op.kind <;>
            simp_all [routeOK, image.kind, image.start, image.qubits,
              routeReady, IdentityTransport.route, List.all_map, IdentityTransport.qubit_contains]
          exact image.sitesValid.trans valid.2
        · have equation := congrArg State.routes
            (IdentityTransport.protocol_advance rho timing ⟨[], routes, 0⟩ image)
          have equal : (advance timing toEnv ⟨[], routes.map (IdentityTransport.route rho), 0⟩ actual).routes =
              (advance timing fromEnv ⟨[], routes, 0⟩ op).routes.map (IdentityTransport.route rho) := by
            simpa only [IdentityTransport.protocol, List.map_nil, advance] using equation
          rw [equal]
          exact ih rest
  | @enter routes events final id summary tail ih =>
      cases images with
      | @cons _ target _ targets image rest =>
        cases target <;> simp only [IdentityTransport.EventImage] at image
        all_goals try contradiction
        obtain ⟨rfl, rfl⟩ := image
        apply Execution.enter
        rw [forget]
        exact ih rest
  | @leave routes events final id summary tail ih =>
      cases images with
      | @cons _ target _ targets image rest =>
        cases target <;> simp only [IdentityTransport.EventImage] at image
        all_goals try contradiction
        obtain ⟨rfl, rfl⟩ := image
        exact .leave (ih rest)

theorem admitted (rho : IdentityTransport.Renaming) {timing : SysParams}
    {fromEnv toEnv : String → Nat} {sources targets : List CallMemory.Action}
    (images : List.Forall₂ (IdentityTransport.ActionImage rho fromEnv toEnv) sources targets)
    (saved : Admitted timing fromEnv sources) : Admitted timing toEnv targets := by
  obtain ⟨after, ran⟩ := saved
  exact ⟨after.map (IdentityTransport.route rho),
    execution rho (IdentityTransport.events_images rho fromEnv toEnv images) ran⟩

def action (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat) :
    CallMemory.Action → CallMemory.Action
  | .primitive op => .primitive (RegisterOffset.operation env quantum classical op)
  | .call summary => .call
      (IdentityTransport.frameSummary (RegisterOffset.frameRenaming quantum classical) summary)

theorem actions (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (source : List CallMemory.Action) :
    List.Forall₂ (IdentityTransport.ActionImage (RegisterOffset.frameRenaming quantum classical) env env)
      source (source.map (action env quantum classical)) := by
  induction source with
  | nil => exact .nil
  | cons head tail ih =>
      apply List.Forall₂.cons _ ih
      cases head with
      | primitive op => exact RegisterOffset.image env quantum classical op
      | call summary => rfl

#verify_clean forget
#verify_clean execution
#verify_clean admitted
#verify_clean actions
end FormalRV.QParamSpecSys.PublicOffsetRouting
