import FormalRV.QParamSpecSys.CallMemory.IdentityFrames
import FormalRV.QParamSpecSys.Core.OrderingTransport

/-! Local action images determine the entire canonical event order and transport a complete
opaque-memory certificate. The caller does not supply a sorted-event proof or rerun the ledger.
-/
namespace FormalRV.QParamSpecSys.IdentityTransport
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (ρ : Renaming) (fromEnv toEnv : String → Nat)

def ActionImage : Action → Action → Prop
  | .primitive source, .primitive target => OpImage ρ fromEnv toEnv source target
  | .call source, .call target => target = frameSummary ρ source
  | _, _ => False

instance (source target : Action) : Decidable (ActionImage ρ fromEnv toEnv source target) := by
  cases source <;> cases target <;> unfold ActionImage <;> infer_instance

theorem event_time {source target : Event} (h : EventImage ρ fromEnv toEnv source target) :
    target.time toEnv = source.time fromEnv := by
  cases source <;> cases target <;> simp only [EventImage] at h
  · exact h.start
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl

theorem event_rank {source target : Event} (h : EventImage ρ fromEnv toEnv source target) :
    target.rank = source.rank := by
  cases source <;> cases target <;> simp only [EventImage] at h
  · rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl

theorem unsorted_images {sources targets : List Action}
    (images : List.Forall₂ (ActionImage ρ fromEnv toEnv) sources targets) :
    List.Forall₂ (EventImage ρ fromEnv toEnv) (unsorted sources) (unsorted targets) := by
  have indexed (first : Nat) :
      List.Forall₂ (EventImage ρ fromEnv toEnv)
        ((sources.zipIdx first).flatMap (fun (action, id) ↦ match action with
          | .primitive op => [.primitive op]
          | .call summary => [.enter id summary, .leave id summary]))
        ((targets.zipIdx first).flatMap (fun (action, id) ↦ match action with
          | .primitive op => [.primitive op]
          | .call summary => [.enter id summary, .leave id summary])) := by
    induction images generalizing first with
    | nil => exact .nil
    | @cons source target sources targets h tail ih =>
      cases source <;> cases target <;> simp only [ActionImage] at h
      · exact .cons h (ih (first + 1))
      · cases h
        exact .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (ih (first + 1)))
  exact indexed 0

theorem events_images {sources targets : List Action}
    (images : List.Forall₂ (ActionImage ρ fromEnv toEnv) sources targets) :
    List.Forall₂ (EventImage ρ fromEnv toEnv) (events fromEnv sources) (events toEnv targets) := by
  exact OrderingTransport.byTimeRank (EventImage ρ fromEnv toEnv)
    (Event.time fromEnv) Event.rank (Event.time toEnv) Event.rank
    (event_time ρ fromEnv toEnv) (event_rank ρ fromEnv toEnv)
    (unsorted_images ρ fromEnv toEnv images)

theorem operations_ordered {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    List.Forall₂ (OpImage ρ fromEnv toEnv)
      (StableSort.byTime (fun op ↦ op.startAt.toNs fromEnv) sources)
      (StableSort.byTime (fun op ↦ op.startAt.toNs toEnv) targets) :=
  OrderingTransport.byTime (OpImage ρ fromEnv toEnv) _ _ (fun h ↦ h.start) images

@[simp] theorem frame_initial (inputs : List Lifetimes.Key) :
    frameState ρ (initial inputs) = initial (inputs.map ρ.qubit) := by
  simp [frameState, initial, memory, Lifetimes.initial, lease, List.map_map, Function.comp_def]

/-- Transport an admitted source action list, including ownership, closure and the peak ledger. -/
def memoryCertificate {timing : SysParams} {sources targets : List Action}
    {inputs : List Lifetimes.Key}
    (images : List.Forall₂ (ActionImage ρ fromEnv toEnv) sources targets)
    (cert : CallMemory.Certificate timing fromEnv sources inputs) :
    CallMemory.Certificate timing toEnv targets (inputs.map ρ.qubit) where
  final := frameState ρ cert.final
  executed := by
    rw [← frame_initial, frame_run ρ timing (events_images ρ fromEnv toEnv images), cert.executed]
    rfl
  uniqueInputs := by rw [unique]; exact cert.uniqueInputs
  closed := by simp only [frameState, cert.closed, List.map_nil]

#verify_clean unsorted_images
#verify_clean events_images
#verify_clean operations_ordered
#verify_clean memoryCertificate
end FormalRV.QParamSpecSys.IdentityTransport
