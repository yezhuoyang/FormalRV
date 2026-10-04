import FormalRV.QParamSpecSys.Guarded.GuardedServiceAssembly

/-! Service contracts compose over the original scoped event languages. Each contract retains
an assertion about its exact physical operations, so mandatory work evidence used for lower
bounds can travel with an upper-bound reservation. Arbitrary monotone iteration boundaries
support nested and unequal-duration calls without enumerating guard choices.

These rules reuse the canonical service checker and its reservation composition theorem.
Lifetime, protocol, opaque ownership and machine admission remain required separately. -/
namespace FormalRV.QParamSpecSys.GuardedServiceContracts
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace GadgetServices
open GuardedServiceAssembly
set_option autoImplicit false

/-- Every allowed path has a canonical service implementation and the stated operation fact. -/
def Contract (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (reservation : Reservation)
    (allowed : Language) (post : List SysOp → Prop) : Prop :=
  ∀ events, allowed events →
    ∃ implementation : Implementation timing env factories reservation events,
      post implementation.ops

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint} {reservation : Reservation}
  {allowed : Language} {post : List SysOp → Prop}

theorem of_implementation {events : List Event}
    (implementation : Implementation timing env factories reservation events)
    (evidence : post implementation.ops) :
    Contract timing env factories reservation (fun trace ↦ trace = events) post := by
  rintro _ rfl
  exact ⟨implementation, evidence⟩

theorem empty_contract (ordered : reservation.startNs ≤ reservation.finishNs)
    (evidence : post []) :
    Contract timing env factories reservation SystemInstrumentPaths.empty post := by
  rintro _ rfl
  exact ⟨GuardedServiceAssembly.empty reservation ordered, evidence⟩

theorem consequence (body : Contract timing env factories reservation allowed post)
    (selected : Language) (weaker : List SysOp → Prop)
    (included : ∀ events, selected events → allowed events)
    (leave : ∀ ops, post ops → weaker ops) :
    Contract timing env factories reservation selected weaker := by
  intro events permitted
  obtain ⟨implementation, evidence⟩ := body events (included events permitted)
  exact ⟨implementation, leave _ evidence⟩

/-- A skipped body must also establish its exported work fact; optional work cannot become
a mandatory lower bound merely because the call reserves enough time to run it. -/
theorem guard_contract (body : Contract timing env factories reservation allowed post)
    (ordered : reservation.startNs ≤ reservation.finishNs) (skipped : post []) :
    Contract timing env factories reservation (fun events ↦ events = [] ∨ allowed events)
      post := by
  intro events permitted
  rcases permitted with omitted | taken
  · exact empty_contract ordered skipped events omitted
  · exact body events taken

/-- Sequential calls reuse capacity only after their full reservation windows are separated. -/
theorem sequence_contract {left right : Reservation} {a b : Language}
    {firstPost secondPost : List SysOp → Prop}
    (first : Contract timing env factories left a firstPost)
    (second : Contract timing env factories right b secondPost)
    (ordered : reservation.startNs ≤ reservation.finishNs)
    (firstInside : reservation.startNs ≤ left.startNs ∧ left.finishNs ≤ reservation.finishNs)
    (secondInside : reservation.startNs ≤ right.startNs ∧ right.finishNs ≤ reservation.finishNs)
    (separated : left.finishNs ≤ right.startNs)
    (firstProfile : ∀ axis, left.profile.capacity axis ≤ reservation.profile.capacity axis)
    (secondProfile : ∀ axis, right.profile.capacity axis ≤ reservation.profile.capacity axis)
    (join : ∀ firstOps secondOps, firstPost firstOps → secondPost secondOps →
      post (firstOps ++ secondOps)) :
    Contract timing env factories reservation (append a b) post := by
  intro events permitted
  obtain ⟨firstEvents, secondEvents, firstPath, secondPath, rfl⟩ := permitted
  obtain ⟨first, firstFact⟩ := first firstEvents firstPath
  obtain ⟨second, secondFact⟩ := second secondEvents secondPath
  exact ⟨GuardedServiceAssembly.sequential first second reservation ordered firstInside
    secondInside separated firstProfile secondProfile, join _ _ firstFact secondFact⟩

/-- Full-span reservations between consecutive boundaries, with a shared service profile. -/
def window (boundary : Nat → Nat) (profile : Profile) (start count : Nat) : Reservation :=
  ⟨boundary start, boundary (start + count), profile⟩

/-- One local contract proves every loop count and every combination of branch outcomes.
The postcondition can count transfers, decoder work or other facts about the exact trace. -/
theorem range_contract (boundary : Nat → Nat) (monotone : Monotone boundary)
    (profile : Profile) (languages : Nat → Language)
    (facts : Nat → Nat → List SysOp → Prop)
    (terminal : ∀ start, facts start 0 [])
    (step : ∀ i, Contract timing env factories (window boundary profile i 1)
      (languages i) (facts i 1))
    (join : ∀ start count first rest, facts start 1 first → facts (start + 1) count rest →
      facts start (count + 1) (first ++ rest)) (start count : Nat) :
    Contract timing env factories (window boundary profile start count)
      (trips languages (List.range' start count)) (facts start count) := by
  induction count generalizing start with
  | zero => exact empty_contract (Nat.le_refl _) (terminal start)
  | succ count ih =>
      rw [List.range'_succ]
      apply sequence_contract (step start) (ih (start + 1))
      · exact monotone (by omega)
      · exact ⟨Nat.le_refl _, monotone (by omega)⟩
      · exact ⟨monotone (by omega), monotone (by omega)⟩
      · exact Nat.le_refl _
      · exact fun _ ↦ Nat.le_refl _
      · exact fun _ ↦ Nat.le_refl _
      · exact join start count

/-- The exported operation fact is tied to any other reification of the same source path. -/
theorem exact_evidence (body : Contract timing env factories reservation allowed post)
    {events : List Event} (permitted : allowed events) {ops : List SysOp}
    (reified : Reifies events ops) : post ops := by
  obtain ⟨implementation, evidence⟩ := body events permitted
  rw [SystemPathReification.unique reified implementation.reifies]
  exact evidence

#verify_clean of_implementation
#verify_clean empty_contract
#verify_clean consequence
#verify_clean guard_contract
#verify_clean sequence_contract
#verify_clean range_contract
#verify_clean exact_evidence
end FormalRV.QParamSpecSys.GuardedServiceContracts
