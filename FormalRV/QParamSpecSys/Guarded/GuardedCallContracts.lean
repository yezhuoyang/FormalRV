import FormalRV.QParamSpecSys.Guarded.GuardedCallInterface
import FormalRV.QParamSpecSys.Guarded.GuardedServiceContracts

/-! Package independently proved state and service contracts as the existing opaque interface.
Exact reification joins the two proofs. The boundary predicate retains every touched identity
and forbids releasing a borrowed port, including on branches that do not use that port.
Return evidence comes from the actual local ledger; no union of branch outputs is invented. -/
namespace FormalRV.QParamSpecSys.GuardedCallContracts
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace
open GuardedCallInterface GuardedStateAssembly
set_option autoImplicit false

def respects (env : String → Nat) (interface : Interface) (op : SysOp) : Bool :=
  (LifetimeFrame.touched env op).all (fun key ↦ interface.footprint.contains key) &&
    (Lifetimes.releasedKeys env op).all (fun key ↦ !interface.borrowed.contains key)

/-- A local syntactic boundary proof can be reused independently of the state and service proofs. -/
def Within (env : String → Nat) (interface : Interface) (allowed : Language) : Prop :=
  ∀ events, allowed events → ∃ ops, Reifies events ops ∧ ops.all (respects env interface) = true

variable {timing : SysParams} {env : String → Nat} {interface : Interface}
  {factories : List VerifiedResources.FactoryFootprint} {allowed left right : Language}
  {pre post : Assertion} {fact : List SysOp → Prop}

theorem within_empty : Within env interface empty := by
  rintro events rfl
  exact ⟨[], .nil, rfl⟩

theorem within_append (a : Within env interface left) (b : Within env interface right) :
    Within env interface (append left right) := by
  rintro events ⟨first, rest, firstPath, restPath, rfl⟩
  obtain ⟨a, reifiedA, safeA⟩ := a first firstPath
  obtain ⟨b, reifiedB, safeB⟩ := b rest restPath
  exact ⟨a ++ b, reifies_append reifiedA reifiedB, by simp [safeA, safeB]⟩

theorem within_trips (languages : Nat → Language) (indices : List Nat)
    (localProof : ∀ i ∈ indices, Within env interface (languages i)) :
    Within env interface (trips languages indices) := by
  induction indices with
  | nil => exact within_empty
  | cons i rest ih =>
      exact within_append (localProof i (by simp))
        (ih (fun j member ↦ localProof j (by simp [member])))

/-- Assemble a callee without replaying either interpreter. Its service proof and state proof
must reify the same complete source path, and its actual return must validate the fixed interface. -/
theorem enclose
    (state : GuardedStateAssembly.Contract timing env
      (interface.borrowed.length + interface.privateSlots) allowed pre post)
    (services : GuardedServiceContracts.Contract timing env factories interface.reservation
      allowed fact)
    (boundary : Within env interface allowed)
    (returned : ∀ memory protocol, post memory protocol →
      (interface.summary (CallLifetimeContract.retained interface.borrowed memory)).valid = true)
    (protocol : Protocol.State)
    (entry : pre (Lifetimes.initial interface.borrowed) protocol)
    (events : List Event) (permitted : allowed events) :
    ∃ implementation : Implementation timing env (VerifiedResources.factoryDemand factories)
        interface protocol events,
      post implementation.body.execution.memoryAfter implementation.body.execution.protocolAfter ∧
        fact implementation.body.ops := by
  obtain ⟨body, after⟩ := state _ _ entry events permitted
  obtain ⟨service, evidence⟩ := services events permitted
  obtain ⟨ops, reified, safe⟩ := boundary events permitted
  have same := SystemPathReification.unique body.reifies service.reifies
  have boundarySame := SystemPathReification.unique body.reifies reified
  have safeBody : body.ops.all (respects env interface) = true := boundarySame ▸ safe
  refine ⟨{
    body := body
    services := same ▸ service.services
    footprint := ?_
    noBorrowedRelease := ?_
    validReturn := returned _ _ after }, after, same ▸ evidence⟩
  · apply List.all_eq_true.mpr
    intro op member
    have each := List.all_eq_true.mp safeBody op member
    simp only [respects, Bool.and_eq_true] at each
    exact each.1
  · apply List.all_eq_true.mpr
    intro op member
    have each := List.all_eq_true.mp safeBody op member
    simp only [respects, Bool.and_eq_true] at each
    exact each.2

/-- Evidence retained for each immediate call, including its own exact source path and return. -/
def CallEvidence (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (interfaces : Nat → Interface)
    (protocols : Nat → Protocol.State) (languages : Nat → Language)
    (summaries : Nat → CallMemory.Summary) (i : Nat)
    (group : GadgetServices.CertifiedGroup timing env extra) : Prop :=
  ∃ events, languages i events ∧
    ∃ implementation : Implementation timing env extra (interfaces i) (protocols i) events,
      group = implementation.group ∧ implementation.summary = summaries i

/-- Assemble immediate call evidence for a dynamically selected loop path. Each occurrence may
choose a different branch. The exact flattened operations retain all payloads and multiplicities. -/
theorem collect_trips {extra : MachineContract.Axis → SysOp → Nat}
    (interfaces : Nat → Interface) (protocols : Nat → Protocol.State)
    (languages : Nat → Language) (summaries : Nat → CallMemory.Summary)
    (localProof : ∀ i events, languages i events →
      ∃ implementation : Implementation timing env extra (interfaces i) (protocols i) events,
        implementation.summary = summaries i)
    (indices : List Nat) (events : List Event) (permitted : trips languages indices events) :
    ∃ groups : List (GadgetServices.CertifiedGroup timing env extra),
      List.Forall₂ (CallEvidence timing env extra interfaces protocols languages summaries)
        indices groups ∧ Reifies events (groups.flatMap GadgetServices.CertifiedGroup.ops) := by
  induction indices generalizing events with
  | nil =>
      subst events
      exact ⟨[], .nil, .nil⟩
  | cons i rest ih =>
      obtain ⟨first, tail, firstPath, tailPath, rfl⟩ := permitted
      obtain ⟨head, actual⟩ := localProof i first firstPath
      obtain ⟨groups, evidence, reified⟩ := ih tail tailPath
      exact ⟨head.group :: groups,
        .cons ⟨first, firstPath, head, rfl, actual⟩ evidence,
        reifies_append head.body.reifies reified⟩

theorem evidence_reservations {extra : MachineContract.Axis → SysOp → Nat}
    {interfaces : Nat → Interface} {protocols : Nat → Protocol.State}
    {languages : Nat → Language} {summaries : Nat → CallMemory.Summary}
    {indices : List Nat} {groups : List (GadgetServices.CertifiedGroup timing env extra)}
    (evidence : List.Forall₂
      (CallEvidence timing env extra interfaces protocols languages summaries) indices groups) :
    groups.map GadgetServices.CertifiedGroup.reservation =
      indices.map (fun i ↦ (interfaces i).reservation) := by
  induction evidence with
  | nil => rfl
  | cons localProof rest ih =>
      obtain ⟨events, permitted, implementation, rfl, actual⟩ := localProof
      simpa only [List.map_cons] using congrArg ((interfaces _).reservation :: ·) ih

/-- All canonical child-reservation checks follow from consecutive full windows, independently
of which implementation occupies each window. Every service axis is checked at the boundary. -/
theorem consecutive_reservations {extra : MachineContract.Axis → SysOp → Nat}
    (boundary : Nat → Nat) (monotone : Monotone boundary) (profile : GadgetServices.Profile)
    (count : Nat) (groups : List (GadgetServices.CertifiedGroup timing env extra))
    (aligned : groups.map GadgetServices.CertifiedGroup.reservation =
      (List.range count).map (fun i ↦
        (⟨boundary i, boundary (i + 1), profile⟩ : GadgetServices.Reservation))) :
    ReservationAdmission.parentFits groups ⟨boundary 0, boundary count, profile⟩ = true := by
  have memberWindow (group : GadgetServices.CertifiedGroup timing env extra)
      (member : group ∈ groups) : ∃ i, i < count ∧
        group.reservation = ⟨boundary i, boundary (i + 1), profile⟩ := by
    have mapped : group.reservation ∈ groups.map GadgetServices.CertifiedGroup.reservation :=
      List.mem_map.mpr ⟨group, member, rfl⟩
    rw [aligned] at mapped
    obtain ⟨i, index, same⟩ := List.mem_map.mp mapped
    exact ⟨i, List.mem_range.mp index, same.symm⟩
  have ordered : groups.Pairwise (fun a b ↦
      a.reservation.finishNs ≤ b.reservation.startNs) := by
    have windows : (groups.map GadgetServices.CertifiedGroup.reservation).Pairwise
        (fun a b ↦ a.finishNs ≤ b.startNs) := by
      rw [aligned, List.pairwise_map]
      have indices : (List.range count).Pairwise (· < ·) := List.pairwise_lt_range
      exact indices.imp (fun {i j} less ↦ monotone (by omega))
    simpa only [List.pairwise_map] using windows
  have load (axis : MachineContract.Axis) (time : Nat) :
      GadgetServices.load groups axis time ≤ profile.capacity axis := by
    apply GadgetServices.sequential_load_bound groups ordered axis time
    intro group member
    obtain ⟨i, _, same⟩ := memberWindow group member
    simpa only [same] using Nat.le_refl (profile.capacity axis)
  simp only [ReservationAdmission.parentFits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨monotone (Nat.zero_le _), ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro group member
    obtain ⟨i, index, same⟩ := memberWindow group member
    simpa only [same, decide_eq_true_eq] using
      And.intro (monotone (Nat.zero_le i)) (monotone (by omega : i + 1 ≤ count))
  · apply List.all_eq_true.mpr
    intro anchor _
    apply List.all_eq_true.mpr
    intro axis _
    simpa only [decide_eq_true_eq] using load axis anchor.reservation.startNs

#verify_clean within_empty
#verify_clean within_append
#verify_clean within_trips
#verify_clean enclose
#verify_clean collect_trips
#verify_clean evidence_reservations
#verify_clean consecutive_reservations
end FormalRV.QParamSpecSys.GuardedCallContracts
