import FormalRV.QParamSpecSys.Composition.IdentityTransport
import FormalRV.QParamSpecSys.CallMemory.CallMemory

/-! Opaque call-memory transport. Renaming does not change an interval or release private slots
early. Borrowed identities, private identities, and returned leases all use the same injection.
-/
namespace FormalRV.QParamSpecSys.IdentityTransport
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable (ρ : Renaming)

def frameSummary (item : Summary) : Summary :=
  {item with
    borrowed := item.borrowed.map ρ.qubit
    privateKeys := item.privateKeys.map ρ.qubit
    outputs := item.outputs.map (lease ρ)}
def frameEntry (item : Nat × Summary) : Nat × Summary := (item.1, frameSummary ρ item.2)
def frameState (state : State) : State :=
  ⟨memory ρ state.outside, state.frames.map (frameEntry ρ), state.peak⟩

def EventImage (fromEnv toEnv : String → Nat) : Event → Event → Prop
  | .primitive source, .primitive target => OpImage ρ fromEnv toEnv source target
  | .enter id item, .enter next other => next = id ∧ other = frameSummary ρ item
  | .leave id item, .leave next other => next = id ∧ other = frameSummary ρ item
  | _, _ => False

instance (fromEnv toEnv : String → Nat) (source target : Event) :
    Decidable (EventImage ρ fromEnv toEnv source target) := by
  cases source <;> cases target <;> unfold EventImage <;> infer_instance

theorem lease_injective : Function.Injective (lease ρ) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ equal
  simpa [lease] using equal

theorem summary_injective : Function.Injective (frameSummary ρ) := by
  intro a b equal
  have borrowed := List.map_injective_iff.mpr ρ.qubit_injective (congrArg Summary.borrowed equal)
  have privateKeys := List.map_injective_iff.mpr ρ.qubit_injective
    (congrArg Summary.privateKeys equal)
  have outputs := List.map_injective_iff.mpr (lease_injective ρ) (congrArg Summary.outputs equal)
  cases a
  cases b
  simp only [frameSummary, Summary.mk.injEq] at equal ⊢
  exact ⟨equal.1, equal.2.1, borrowed, privateKeys, equal.2.2.2.2.1, outputs⟩

@[simp] theorem summary_equal (a b : Summary) :
    frameSummary ρ a = frameSummary ρ b ↔ a = b := (summary_injective ρ).eq_iff

@[simp] theorem summary_valid (item : Summary) : (frameSummary ρ item).valid = item.valid := by
  simp only [Summary.valid, frameSummary, unique, List.all_map, List.map_map, Function.comp_def,
    lease, qubit_contains, List.length_map]
  simp only [← Function.comp_def, ← List.map_map, unique]
  rfl

@[simp] theorem footprint (item : Summary) :
    (frameSummary ρ item).footprint = item.footprint.map ρ.qubit := by
  simp [Summary.footprint, frameSummary]

@[simp] theorem unprotected_image (state : State) (keys : List Lifetimes.Key) :
    unprotected (frameState ρ state) (keys.map ρ.qubit) = unprotected state keys := by
  simp only [unprotected, frameState, List.all_map, frameEntry, Function.comp_def, footprint,
    qubit_contains]

@[simp] theorem demand_image (state : State) : demand (frameState ρ state) = demand state := by
  simp [demand, frameState, memory, frameEntry, frameSummary, List.map_map, Function.comp_def]

theorem transition_image (timing : SysParams) {fromEnv toEnv : String → Nat}
    {source target : Event} (h : EventImage ρ fromEnv toEnv source target) (state : State) :
    transition timing toEnv (frameState ρ state) target =
      (transition timing fromEnv state source).map
        (fun result ↦ (memory ρ result.1, result.2.map (frameEntry ρ))) := by
  cases source <;> cases target <;> simp only [EventImage] at h
  all_goals try contradiction
  · rename_i source target
    have touched : LifetimeFrame.touched toEnv target =
        (LifetimeFrame.touched fromEnv source).map ρ.qubit := by
      simp [LifetimeFrame.touched, LifetimeFrame.opened, h.allocated, h.work, h.used, h.released]
    simp only [transition, touched, unprotected_image]
    cases guard : unprotected state (LifetimeFrame.touched fromEnv source) <;>
      cases ran : Lifetimes.step timing fromEnv state.outside source <;>
      simp [guard, frameState, memory_step ρ timing state.outside h, ran]
  · obtain ⟨rfl, rfl⟩ := h
    simp only [transition, frameState, List.any_map, Function.comp_def, frameEntry,
      Prod.mk.injEq, summary_equal, summary_valid]
    simp [frameSummary, memory, lease, footprint, Summary.footprint, unprotected, frameEntry,
      Function.comp_def, List.map_map, List.filter_map, apply_ite, Lifetimes.available]
    split <;> simp_all [frameEntry, frameSummary, memory, lease,
      List.map_map, Function.comp_def, apply_ite, Lifetimes.available]
    · rename_i accepted
      exact ⟨accepted.1.1.1.2, accepted.2⟩
    · assumption
  · obtain ⟨rfl, rfl⟩ := h
    simp only [transition, frameState, List.any_map, Function.comp_def, frameEntry,
      Prod.mk.injEq, summary_equal]
    simp [frameSummary, memory, lease, Function.comp_def, List.map_map, List.filter_map,
      Lifetimes.available]
    split <;> simp_all [frameEntry, frameSummary, memory, lease,
      List.map_map, Function.comp_def, apply_ite, Lifetimes.available]
    all_goals try rfl

theorem frame_step (timing : SysParams) {fromEnv toEnv : String → Nat}
    {source target : Event} (h : EventImage ρ fromEnv toEnv source target) (state : State) :
    step timing toEnv (frameState ρ state) target =
      (step timing fromEnv state source).map (frameState ρ) := by
  simp only [step, transition_image ρ timing h state]
  cases transition timing fromEnv state source with
  | none => rfl
  | some result =>
    simp [frameState, demand, memory, frameEntry, frameSummary, List.map_map, Function.comp_def]

theorem frame_run (timing : SysParams) {fromEnv toEnv : String → Nat}
    {sources targets : List Event}
    (images : List.Forall₂ (EventImage ρ fromEnv toEnv) sources targets) (state : State) :
    run timing toEnv targets (frameState ρ state) =
      (run timing fromEnv sources state).map (frameState ρ) := by
  induction images generalizing state with
  | nil => rfl
  | cons h tail ih =>
    simp only [run, frame_step ρ timing h state]
    cases step timing fromEnv state _ with
    | none => rfl
    | some next => exact ih next

#verify_clean summary_injective
#verify_clean transition_image
#verify_clean frame_run
end FormalRV.QParamSpecSys.IdentityTransport
