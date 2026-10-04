import FormalRV.QParamSpecSys.Guarded.GuardedClosedCallAssembly
import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryResources

/-! Package the closed-call assembler's exact local evidence as the canonical boundary block.
The same calls determine its groups and memory actions, so no opaque call can disappear during
this conversion. Admission reuses the existing memory execution and whole-window service proof.
Named source lookup and selector-dependency proofs remain separate obligations.
-/
namespace FormalRV.QParamSpecSys.GuardedClosedCallBlocks
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace
open GuardedCallInterface GuardedBoundaryAssembly GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat}
  {interfaces : Nat → Interface} {protocols : Nat → Protocol.State}
  {languages : Nat → Language} {summaries : Nat → CallMemory.Summary}
  {indices : List Nat} {groups : List (CertifiedGroup timing env extra)}

theorem entries
    (evidence : List.Forall₂ (GuardedCallContracts.CallEvidence timing env extra interfaces
      protocols languages summaries) indices groups) :
    ∃ entries : List (Entry timing env extra), entries.map Entry.group = groups ∧
      entries.map Entry.action = indices.map (fun i ↦ .call (summaries i)) := by
  induction evidence with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons head tail ih =>
      obtain ⟨events, permitted, implementation, rfl, actual⟩ := head
      obtain ⟨rest, sameGroups, sameActions⟩ := ih
      exact ⟨.call implementation :: rest, by simp [Entry.group, sameGroups],
        by simp [Entry.action, sameActions, actual]⟩

theorem block {trace : List Event}
    (evidence : List.Forall₂ (GuardedCallContracts.CallEvidence timing env extra interfaces
      protocols languages summaries) indices groups)
    (reified : Reifies trace (groups.flatMap CertifiedGroup.ops)) :
    ∃ result : Block timing env extra trace, result.groups = groups ∧
      result.actions = indices.map (fun i ↦ .call (summaries i)) := by
  obtain ⟨items, sameGroups, sameActions⟩ := entries evidence
  have exact : Reifies trace (items.flatMap (fun entry ↦ entry.group.ops)) := by
    rw [← sameGroups, List.flatMap_map] at reified
    exact reified
  exact ⟨⟨items, exact⟩, sameGroups, sameActions⟩

theorem mapped_actions (interfaces : Nat → Interface) (count : Nat) :
    (List.range count).map (fun i ↦ .call (GuardedClosedCallAssembly.summaries interfaces i)) =
      GuardedClosedCallAssembly.actions interfaces count := by
  unfold GuardedClosedCallAssembly.actions CallMemoryIterations.actions
  rw [List.map_eq_flatMap]
  rfl

/-- The returned block keeps the exact callee evidence and uses the canonical full-window
admission object. The physical/protocol body proof can then be joined by `Admission.verified`.
-/
theorem assemble (interfaces : Nat → Interface) (protocols : Nat → Protocol.State)
    (languages : Nat → Language) (boundary : Nat → Nat)
    (strict : StrictMono boundary) (profile : Profile)
    (windows : ∀ i, (interfaces i).reservation =
      (⟨boundary i, boundary (i + 1), profile⟩ : Reservation))
    (inputs : List Lifetimes.Key) (supply : MachineContract.Supply) (bound count : Nat)
    (unique : Lifetimes.unique inputs = true) (initialRoom : inputs.length ≤ bound)
    (scopes : ∀ i,
      CallMemoryClosedFamily.Scope inputs (GuardedClosedCallAssembly.summaries interfaces i))
    (room : ∀ i, inputs.length + (interfaces i).privateSlots ≤ bound)
    (qubits : bound ≤ supply.qubits)
    (capacity : ∀ axis, profile.capacity axis ≤ MachineContract.capacity supply axis)
    (localProof : ∀ i events, languages i events →
      ∃ implementation : Implementation timing env extra (interfaces i) (protocols i) events,
        implementation.summary = GuardedClosedCallAssembly.summaries interfaces i)
    (events : List Event) (permitted : trips languages (List.range count) events) :
    ∃ result : Block timing env extra events,
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env extra interfaces protocols
        languages (GuardedClosedCallAssembly.summaries interfaces)) (List.range count)
        result.groups ∧
      result.actions = GuardedClosedCallAssembly.actions interfaces count ∧
      ∃ admitted : Admission result inputs supply bound (boundary count),
        admitted.memory.final.outside.live.map Lifetimes.Lease.key = inputs := by
  obtain ⟨groups, evidence, reified, parent, memory⟩ :=
    GuardedClosedCallAssembly.assemble interfaces protocols languages boundary strict profile
      windows inputs bound count unique initialRoom scopes room localProof events permitted
  obtain ⟨result, sameGroups, sameActions⟩ := block evidence reified
  have actions : result.actions = GuardedClosedCallAssembly.actions interfaces count :=
    sameActions.trans (mapped_actions interfaces count)
  rw [← actions] at memory
  obtain ⟨memory, peak, returned⟩ := memory
  have envelope := ReservationAdmission.parentFits_sound parent
  have services : ReservationAdmission.fits result.groups (MachineContract.capacity supply) =
      true := by
    rw [sameGroups]
    apply List.all_eq_true.mpr
    intro anchor member
    apply List.all_eq_true.mpr
    intro axis _
    apply decide_eq_true
    apply (envelope.2.2 axis anchor.reservation.startNs).trans
    unfold Reservation.load
    split
    · exact capacity axis
    · exact Nat.zero_le _
  have ends : result.groups.all (fun group ↦
      decide (group.reservation.finishNs ≤ boundary count)) = true := by
    rw [sameGroups]
    exact List.all_eq_true.mpr fun group member ↦ decide_eq_true (envelope.2.1 group member).2
  refine ⟨result, ?_, actions, ⟨memory, peak, qubits, services, ends⟩, returned⟩
  rwa [sameGroups]

#verify_clean entries
#verify_clean block
#verify_clean mapped_actions
#verify_clean assemble
end FormalRV.QParamSpecSys.GuardedClosedCallBlocks
