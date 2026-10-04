import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment
import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly

/-! Reindex saved source service groups and opaque registries under another environment.
Only closure of the already materialized data is inspected. The original service, storage
and memory proofs supply admission; no implementation interpreter is run again.
-/
namespace FormalRV.QParamSpecSys.SourceEnvironmentGroups
open FormalRV.System.SysProg Materialize SourceServices GadgetServices ReservationAdmission
open IdentityTransport ClosedOperationEnvironment
set_option autoImplicit false

variable {timing : SysParams} {fromGlobals toGlobals : Bindings}
  {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}

abbrev Closed {env : String → Nat}
    (items : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories))) : Prop :=
  ∀ item ∈ items, item.ops.all (opClosed []) = true

def group (item : CertifiedGroup timing (envOf fromGlobals)
    (VerifiedResources.factoryDemand factories)) (closed : item.ops.all (opClosed []) = true) :
    CertifiedGroup timing (envOf toGlobals) (VerifiedResources.factoryDemand factories) :=
  IdentityTransport.group OperandNormalization.identity timing factories item item.ops
    (images (envOf fromGlobals) (envOf toGlobals) item.ops closed)

def groups (items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories))
    (closed : Closed items) :
    Groups timing toGlobals (VerifiedResources.factoryDemand factories) :=
  match items with
  | [] => []
  | item :: rest => group item (closed item (List.mem_cons_self)) ::
      groups rest (fun other member ↦ closed other (List.mem_cons_of_mem _ member))

theorem groups_ops (items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories))
    (closed : Closed items) :
    (groups (toGlobals := toGlobals) items closed).flatMap CertifiedGroup.ops =
      items.flatMap CertifiedGroup.ops := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simpa only [groups, List.flatMap_cons, group, IdentityTransport.group] using
        congrArg (List.append item.ops) (ih _)

theorem groups_append
    (left right : Groups timing fromGlobals (VerifiedResources.factoryDemand factories))
    (closed : Closed (left ++ right)) (leftClosed : Closed left) (rightClosed : Closed right) :
    groups (toGlobals := toGlobals) (left ++ right) closed =
      groups left leftClosed ++ groups right rightClosed := by
  induction left with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.cons_append, groups]
      congr 1
      exact ih _ _

theorem groups_all
    (items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories))
    (closed : Closed items) (predicate : Reservation → Bool) :
    (groups (toGlobals := toGlobals) items closed).all (fun item ↦ predicate item.reservation) =
      items.all (fun item ↦ predicate item.reservation) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simpa only [groups, List.all_cons, group, IdentityTransport.group] using
        congrArg (Bool.and (predicate item.reservation)) (ih _)

theorem groups_load
    (items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories))
    (closed : Closed items) (axis : MachineContract.Axis) (time : Nat) :
    load (groups (toGlobals := toGlobals) items closed) axis time = load items axis time := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simpa only [groups, load, List.map_cons, List.sum_cons, group, IdentityTransport.group] using
        congrArg (Nat.add (item.reservation.load axis time)) (ih _)

theorem groups_fit
    (items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories))
    (closed : Closed items) (capacity : MachineContract.Axis → Nat) :
    fits (groups (toGlobals := toGlobals) items closed) capacity = fits items capacity := by
  unfold fits
  simp_rw [groups_load]
  exact groups_all (toGlobals := toGlobals) items closed (fun reservation ↦
    MachineContract.Axis.all.all (fun axis ↦
      decide (load items axis reservation.startNs ≤ capacity axis)))

theorem parent_fit
    (items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories))
    (closed : Closed items) (parent : Reservation) :
    parentFits (groups (toGlobals := toGlobals) items closed) parent = parentFits items parent := by
  have contained := groups_all (toGlobals := toGlobals) items closed (fun reservation ↦
    decide (parent.startNs ≤ reservation.startNs ∧ reservation.finishNs ≤ parent.finishNs))
  simp only [parentFits, groups_fit, contained]

def entryClosed {item : CertifiedGroup timing (envOf fromGlobals)
    (VerifiedResources.factoryDemand factories)} {action : CallMemory.Action} :
    EntryEvidence timing fromGlobals fields (VerifiedResources.factoryDemand factories)
      item action → Bool
  | .primitive _ _ _ => true
  | .call _ _ actions _ _ _ => actionsClosed actions

def registryClosed {items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action} :
    Registry timing fromGlobals fields (VerifiedResources.factoryDemand factories)
      items actions → Bool
  | .nil => true
  | .cons first rest => entryClosed first && registryClosed rest

def entry {item : CertifiedGroup timing (envOf fromGlobals)
    (VerifiedResources.factoryDemand factories)} {action : CallMemory.Action}
    (saved : EntryEvidence timing fromGlobals fields (VerifiedResources.factoryDemand factories)
      item action) (closed : item.ops.all (opClosed []) = true)
    (inside : entryClosed saved = true) :
    EntryEvidence timing toGlobals fields (VerifiedResources.factoryDemand factories)
      (group item closed) action := by
  cases saved with
  | primitive op actual => exact .primitive _ op actual
  | call name actions storage memory physical =>
      let ops := images (envOf fromGlobals) (envOf toGlobals) item.ops closed
      let acts := action_images (envOf fromGlobals) (envOf toGlobals) actions inside
      have summary := memorySummary_image OperandNormalization.identity
        (envOf fromGlobals) (envOf toGlobals) ops acts storage memory
      rw [summary_identity] at summary
      rw [← summary]
      exact .call (group item closed) name actions
        (lifetimeContract OperandNormalization.identity (envOf fromGlobals) (envOf toGlobals)
          ops storage)
        (localMemory OperandNormalization.identity (envOf fromGlobals) (envOf toGlobals)
          ops acts memory)
        (by rw [localMemory_final]; exact physical)

noncomputable def registry
    {items : Groups timing fromGlobals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action}
    (saved : Registry timing fromGlobals fields (VerifiedResources.factoryDemand factories)
      items actions) (closed : Closed items) (inside : registryClosed saved = true) :
    Registry timing toGlobals fields (VerifiedResources.factoryDemand factories)
      (groups items closed) actions := by
  induction saved with
  | nil => exact .nil
  | cons first rest ih =>
      have accepted : entryClosed first = true ∧ registryClosed rest = true := by
        simpa only [registryClosed, Bool.and_eq_true] using inside
      exact .cons (entry first (closed _ List.mem_cons_self) accepted.1)
        (ih (fun item member ↦ closed item (List.mem_cons_of_mem _ member)) accepted.2)

#verify_clean group
#verify_clean groups_ops
#verify_clean groups_append
#verify_clean groups_all
#verify_clean groups_load
#verify_clean groups_fit
#verify_clean parent_fit
#verify_clean entry
#verify_clean registry

end FormalRV.QParamSpecSys.SourceEnvironmentGroups
