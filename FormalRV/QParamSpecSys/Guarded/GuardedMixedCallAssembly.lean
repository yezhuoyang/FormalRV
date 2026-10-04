import FormalRV.QParamSpecSys.Guarded.GuardedCallContracts
import FormalRV.QParamSpecSys.CallMemory.ClosedMixedCallFamily

/-! Source-path assembly for closed opaque calls followed by passive system instructions.
Only local callee implementations are selected on each guard path. Their original operation
lists remain interleaved with the caller suffixes; no branch union or callee replay is used.
Memory event order and all reserved service axes are derived from local boundary contracts.
The resulting object still requires physical protocol/SSA composition for final admission. -/
namespace FormalRV.QParamSpecSys.GuardedMixedCallAssembly
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
open GadgetServices
set_option autoImplicit false

def summaries (interfaces : Nat → Interface) (i : Nat) : CallMemory.Summary :=
  (interfaces i).summary []

def language (calls tails : Nat → Language) (i : Nat) : Language := append (calls i) (tails i)

def interleave {α : Type*} (suffix : Nat → α) : List Nat → List α → List α
  | i :: indices, call :: calls => call :: suffix i :: interleave suffix indices calls
  | _, _ => []

variable {timing : SysParams} {env : String → Nat} {extra : MachineContract.Axis → SysOp → Nat}

theorem collect (interfaces : Nat → Interface) (protocols : Nat → Protocol.State)
    (calls tails : Nat → Language) (suffix : Nat → CertifiedGroup timing env extra)
    (localProof : ∀ i events, calls i events →
      ∃ implementation : Implementation timing env extra (interfaces i) (protocols i) events,
        implementation.summary = summaries interfaces i)
    (tailProof : ∀ i events, tails i events → Reifies events (suffix i).ops)
    (indices : List Nat) (events : List Event)
    (permitted : trips (language calls tails) indices events) :
    ∃ groups : List (CertifiedGroup timing env extra),
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env extra interfaces protocols calls
        (summaries interfaces)) indices groups ∧
      Reifies events ((interleave suffix indices groups).flatMap CertifiedGroup.ops) := by
  induction indices generalizing events with
  | nil =>
      subst events
      exact ⟨[], .nil, .nil⟩
  | cons i indices ih =>
      obtain ⟨first, rest, firstPath, restPath, rfl⟩ := permitted
      obtain ⟨callee, tail, calleePath, tailPath, rfl⟩ := firstPath
      obtain ⟨implementation, same⟩ := localProof i callee calleePath
      obtain ⟨groups, evidence, reified⟩ := ih rest restPath
      refine ⟨implementation.group :: groups,
        .cons ⟨callee, calleePath, implementation, rfl, same⟩ evidence, ?_⟩
      simpa only [interleave, List.flatMap_cons, List.append_assoc] using
        reifies_append (reifies_append implementation.body.reifies (tailProof i tail tailPath)) reified

theorem reservations {interfaces : Nat → Interface} {protocols : Nat → Protocol.State}
    {calls : Nat → Language} (suffix : Nat → CertifiedGroup timing env extra)
    {indices : List Nat} {groups : List (CertifiedGroup timing env extra)}
    (evidence : List.Forall₂ (GuardedCallContracts.CallEvidence timing env extra interfaces
      protocols calls (summaries interfaces)) indices groups) :
    (interleave suffix indices groups).map CertifiedGroup.reservation = indices.flatMap
      (fun i ↦ [(interfaces i).reservation, (suffix i).reservation]) := by
  induction evidence with
  | nil => rfl
  | cons head rest ih =>
      obtain ⟨events, permitted, implementation, rfl, same⟩ := head
      simpa only [interleave, List.map_cons, List.flatMap_cons, List.cons_append,
        List.nil_append] using congrArg
          ((interfaces _).reservation :: (suffix _).reservation :: ·) ih

structure Windows (interfaces : Nat → Interface) (suffix : Nat → CertifiedGroup timing env extra)
    (ticks : Nat → Nat) (profile : Profile) : Prop where
  start : ∀ i, ticks i ≤ (interfaces i).reservation.startNs
  separated : ∀ i, (interfaces i).reservation.finishNs ≤ (suffix i).reservation.startNs
  finish : ∀ i, (suffix i).reservation.finishNs ≤ ticks (i + 1)
  tailOrdered : ∀ i, (suffix i).reservation.startNs ≤ (suffix i).reservation.finishNs
  callProfile : ∀ i axis, (interfaces i).reservation.profile.capacity axis ≤ profile.capacity axis
  tailProfile : ∀ i axis, (suffix i).reservation.profile.capacity axis ≤ profile.capacity axis

theorem admitted {interfaces : Nat → Interface} {suffix : Nat → CertifiedGroup timing env extra}
    {ticks : Nat → Nat} {profile : Profile} (windows : Windows interfaces suffix ticks profile)
    (monotone : Monotone ticks) (n : Nat) (groups : List (CertifiedGroup timing env extra))
    (aligned : groups.map CertifiedGroup.reservation = (List.range n).flatMap
      (fun i ↦ [(interfaces i).reservation, (suffix i).reservation])) :
    ReservationAdmission.parentFits groups ⟨ticks 0, ticks n, profile⟩ = true := by
  have within (i : Nat) (reservation : Reservation)
      (member : reservation ∈ [(interfaces i).reservation, (suffix i).reservation]) :
      ticks i ≤ reservation.startNs ∧ reservation.finishNs ≤ ticks (i + 1) ∧
        ∀ axis, reservation.profile.capacity axis ≤ profile.capacity axis := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨windows.start i, (windows.separated i).trans
        ((windows.tailOrdered i).trans (windows.finish i)), windows.callProfile i⟩
    · exact ⟨(windows.start i).trans ((interfaces i).ordered.trans (windows.separated i)),
        windows.finish i, windows.tailProfile i⟩
  have memberWindow (group : CertifiedGroup timing env extra) (member : group ∈ groups) :
      ∃ i, i < n ∧ ticks i ≤ group.reservation.startNs ∧
        group.reservation.finishNs ≤ ticks (i + 1) ∧
        ∀ axis, group.reservation.profile.capacity axis ≤ profile.capacity axis := by
    have mapped : group.reservation ∈ groups.map CertifiedGroup.reservation :=
      List.mem_map.mpr ⟨group, member, rfl⟩
    rw [aligned] at mapped
    obtain ⟨i, index, inside⟩ := List.mem_flatMap.mp mapped
    exact ⟨i, List.mem_range.mp index, within i _ inside⟩
  have ordered : groups.Pairwise (fun a b ↦
      a.reservation.finishNs ≤ b.reservation.startNs) := by
    have order : (groups.map CertifiedGroup.reservation).Pairwise
        (fun a b ↦ a.finishNs ≤ b.startNs) := by
      rw [aligned, List.pairwise_flatMap]
      constructor
      · intro i _
        simpa using windows.separated i
      · apply List.pairwise_lt_range.imp
        intro i j less a inA b inB
        exact (within i a inA).2.1.trans
          ((monotone (Nat.succ_le_of_lt less)).trans (within j b inB).1)
    simpa only [List.pairwise_map] using order
  have load (axis : MachineContract.Axis) (time : Nat) :
      GadgetServices.load groups axis time ≤ profile.capacity axis :=
    sequential_load_bound groups ordered axis time _ (fun group member ↦ by
      obtain ⟨i, _, _, _, capacity⟩ := memberWindow group member
      exact capacity axis)
  simp only [ReservationAdmission.parentFits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨monotone (Nat.zero_le _), ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro group member
    obtain ⟨i, below, start, finish, _⟩ := memberWindow group member
    simpa only [decide_eq_true_eq] using And.intro
      ((monotone (Nat.zero_le i)).trans start) (finish.trans (monotone (by omega)))
  · apply List.all_eq_true.mpr
    intro anchor _
    apply List.all_eq_true.mpr
    intro axis _
    simpa only [decide_eq_true_eq] using load axis anchor.reservation.startNs

theorem assemble (interfaces : Nat → Interface) (protocols : Nat → Protocol.State)
    (calls tails : Nat → Language) (suffix : Nat → CertifiedGroup timing env extra)
    (ticks : Nat → Nat) (profile : Profile) (inputs : List Lifetimes.Key) (bound n : Nat)
    (memoryConditions : ClosedMixedCallFamily.Conditions timing env inputs bound
      (summaries interfaces) (fun i ↦ (suffix i).ops) ticks)
    (windows : Windows interfaces suffix ticks profile)
    (localProof : ∀ i events, calls i events →
      ∃ implementation : Implementation timing env extra (interfaces i) (protocols i) events,
        implementation.summary = summaries interfaces i)
    (tailProof : ∀ i events, tails i events → Reifies events (suffix i).ops)
    (events : List Event) (permitted : trips (language calls tails) (List.range n) events) :
    ∃ callsFound : List (CertifiedGroup timing env extra),
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env extra interfaces protocols calls
        (summaries interfaces)) (List.range n) callsFound ∧
      Reifies events ((interleave suffix (List.range n) callsFound).flatMap CertifiedGroup.ops) ∧
      ReservationAdmission.parentFits (interleave suffix (List.range n) callsFound)
        ⟨ticks 0, ticks n, profile⟩ = true ∧
      ∃ memory : CallMemory.Certificate timing env (CallMemoryIterations.actions
          (ClosedMixedCallFamily.actions (summaries interfaces) (fun i ↦ (suffix i).ops)) n) inputs,
        memory.final.peak ≤ bound ∧ memory.final.outside.live.map Lifetimes.Lease.key = inputs := by
  obtain ⟨groups, evidence, reified⟩ := collect interfaces protocols calls tails suffix
    localProof tailProof (List.range n) events permitted
  exact ⟨groups, evidence, reified,
    admitted windows (ClosedMixedCallFamily.tick_mono memoryConditions) n _
      (reservations suffix evidence),
    ClosedMixedCallFamily.certificate memoryConditions n,
    ClosedMixedCallFamily.peak_bound memoryConditions n,
    ClosedMixedCallFamily.returned_keys memoryConditions n⟩

#verify_clean collect
#verify_clean reservations
#verify_clean admitted
#verify_clean assemble
end FormalRV.QParamSpecSys.GuardedMixedCallAssembly
