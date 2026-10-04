import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths

/-! Structural composition of exact lifetime/protocol returns for guarded source programs.
Assertions constrain complete canonical states, including readiness and historical writes.
No state join, alternate interpreter, or enumeration of whole-program branch assignments is used.
Service reservations and root machine admission remain separate mandatory obligations. -/
namespace FormalRV.QParamSpecSys.GuardedStateAssembly
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false

abbrev Assertion := Lifetimes.Ledger → Protocol.State → Prop

def Contract (timing : SysParams) (env : String → Nat) (bound : Nat)
    (allowed : Language) (pre post : Assertion) : Prop :=
  ∀ memory protocol, pre memory protocol → ∀ events, allowed events →
    ∃ implementation : LocalImplementation timing env memory protocol bound events,
      post implementation.execution.memoryAfter implementation.execution.protocolAfter

variable {timing : SysParams} {env : String → Nat} {bound : Nat}
  {pre middle post : Assertion} {left right : Language}

def exactState (memory : Lifetimes.Ledger) (protocol : Protocol.State) : Assertion :=
  fun m p ↦ m = memory ∧ p = protocol

/-- Import a previously proved local implementation without replaying its execution. -/
theorem of_implementation {memory : Lifetimes.Ledger} {protocol : Protocol.State}
    {events : List Event} (implementation : LocalImplementation timing env memory protocol bound
      events) :
    Contract timing env bound (fun trace ↦ trace = events) (exactState memory protocol)
      (exactState implementation.execution.memoryAfter implementation.execution.protocolAfter) := by
  rintro m p ⟨rfl, rfl⟩ trace rfl
  exact ⟨implementation, rfl, rfl⟩

theorem empty_contract (peak : ∀ memory protocol, pre memory protocol → memory.peak ≤ bound)
    (preserved : ∀ memory protocol, pre memory protocol → post memory protocol) :
    Contract timing env bound empty pre post := by
  intro memory protocol before events permitted
  subst events
  exact ⟨⟨[], .nil, ⟨memory, protocol, rfl, rfl, peak _ _ before⟩⟩,
    preserved _ _ before⟩

theorem sequence_contract (first : Contract timing env bound left pre middle)
    (second : Contract timing env bound right middle post) :
    Contract timing env bound (append left right) pre post := by
  intro memory protocol before events permitted
  obtain ⟨a, b, allowedA, allowedB, rfl⟩ := permitted
  obtain ⟨first, returnedA⟩ := first memory protocol before a allowedA
  obtain ⟨second, returnedB⟩ := second _ _ returnedA b allowedB
  exact ⟨first.thenDo second, returnedB⟩

theorem guard_contract (body : Contract timing env bound left pre post)
    (peak : ∀ memory protocol, pre memory protocol → memory.peak ≤ bound)
    (skipped : ∀ memory protocol, pre memory protocol → post memory protocol) :
    Contract timing env bound (fun events ↦ events = [] ∨ left events) pre post := by
  intro memory protocol before events permitted
  rcases permitted with skippedTrace | takenTrace
  · exact empty_contract peak skipped memory protocol before events skippedTrace
  · exact body memory protocol before events takenTrace

/-- The remaining-index invariant distinguishes every iteration boundary. Its states are
actual returns from preceding choices, so optional writes and leases cannot be forgotten. -/
theorem trips_contract (allowed : Nat → Language) (invariant : List Nat → Assertion)
    (terminal : ∀ memory protocol, invariant [] memory protocol → memory.peak ≤ bound)
    (step : ∀ i rest, Contract timing env bound (allowed i)
      (invariant (i :: rest)) (invariant rest)) (indices : List Nat) :
    Contract timing env bound (trips allowed indices) (invariant indices) (invariant []) := by
  induction indices with
  | nil => exact empty_contract terminal (fun _ _ h ↦ h)
  | cons i rest ih => exact sequence_contract (step i rest) ih

theorem consequence (body : Contract timing env bound left pre post)
    (stronger : Assertion) (weaker : Assertion)
    (enter : ∀ memory protocol, stronger memory protocol → pre memory protocol)
    (leave : ∀ memory protocol, post memory protocol → weaker memory protocol) :
    Contract timing env bound left stronger weaker := by
  intro memory protocol before events permitted
  obtain ⟨implementation, returned⟩ := body memory protocol (enter _ _ before) events permitted
  exact ⟨implementation, leave _ _ returned⟩

/-- Natural-number invariants handle arbitrary counted loops with one local iteration proof. -/
theorem range_contract (allowed : Nat → Language) (invariant : Nat → Assertion)
    (peak : ∀ i memory protocol, invariant i memory protocol → memory.peak ≤ bound)
    (step : ∀ i, Contract timing env bound (allowed i) (invariant i) (invariant (i + 1)))
    (start count : Nat) :
    Contract timing env bound (trips allowed (List.range' start count))
      (invariant start) (invariant (start + count)) := by
  induction count generalizing start with
  | zero => exact empty_contract (peak start) (fun _ _ h ↦ h)
  | succ count ih =>
      rw [List.range'_succ]
      simpa only [Nat.add_assoc, Nat.add_comm 1] using
        sequence_contract (step start) (ih (start + 1))

/-- A source-indexed proof plan. Primitive and opaque-call obligations are local contracts;
the other constructors only compose them through the original control-flow syntax. -/
inductive Plan (timing : SysParams) (env : String → Nat) (bound : Nat)
    (calls : CallLanguages) : (String → Nat) → Nat → SysProg → Assertion → Assertion → Prop where
  | skip {scope offset pre post}
      (peak : ∀ memory protocol, pre memory protocol → memory.peak ≤ bound)
      (preserved : ∀ memory protocol, pre memory protocol → post memory protocol) :
      Plan timing env bound calls scope offset .skip pre post
  | op {scope offset op pre post}
      (body : Contract timing env bound (fun events ↦ events = [⟨scope, offset, op⟩]) pre post) :
      Plan timing env bound calls scope offset (.op op) pre post
  | seq {scope offset a b pre middle post}
      (first : Plan timing env bound calls scope offset a pre middle)
      (second : Plan timing env bound calls scope offset b middle post) :
      Plan timing env bound calls scope offset (.seq a b) pre post
  | guard {scope offset bands body pre post}
      (taken : Plan timing env bound calls scope offset body pre post)
      (peak : ∀ memory protocol, pre memory protocol → memory.peak ≤ bound)
      (skipped : ∀ memory protocol, pre memory protocol → post memory protocol) :
      Plan timing env bound calls scope offset (.guard bands body) pre post
  | loop {scope offset name lo hi period body} (invariant : List Nat → Assertion)
      (terminal : ∀ memory protocol, invariant [] memory protocol → memory.peak ≤ bound)
      (step : ∀ i rest, Plan timing env bound calls
        (SystemInstrument.bind scope name (lo.eval scope + i))
        (offset + i * period.toNs scope) body (invariant (i :: rest)) (invariant rest)) :
      Plan timing env bound calls scope offset (.forRange name lo hi period body)
        (invariant (List.range (hi.eval scope - lo.eval scope))) (invariant [])
  | call {scope offset name args start pre post}
      (body : Contract timing env bound
        (calls name (args.map (fun arg ↦ arg.eval scope)) (offset + start.toNs scope)) pre post) :
      Plan timing env bound calls scope offset (.call name args start) pre post
  | counted {scope offset name lo hi period body} (invariant : Nat → Assertion)
      (peak : ∀ i memory protocol, invariant i memory protocol → memory.peak ≤ bound)
      (step : ∀ i, Plan timing env bound calls
        (SystemInstrument.bind scope name (lo.eval scope + i))
        (offset + i * period.toNs scope) body (invariant i) (invariant (i + 1))) :
      Plan timing env bound calls scope offset (.forRange name lo hi period body)
        (invariant 0) (invariant (hi.eval scope - lo.eval scope))
  | weaken {scope offset program pre post stronger weaker}
      (body : Plan timing env bound calls scope offset program pre post)
      (enter : ∀ memory protocol, stronger memory protocol → pre memory protocol)
      (leave : ∀ memory protocol, post memory protocol → weaker memory protocol) :
      Plan timing env bound calls scope offset program stronger weaker

/-- Assemble every permitted source path using local proofs, without a whole-path interpreter. -/
theorem assemble {calls : CallLanguages} {scope : String → Nat} {offset : Nat}
    {program : SysProg} (plan : Plan timing env bound calls scope offset program pre post) :
    Contract timing env bound (paths calls scope offset program) pre post := by
  induction plan with
  | skip peak preserved => exact empty_contract peak preserved
  | op body => exact body
  | seq _ _ first second => exact sequence_contract first second
  | guard _ peak skipped taken => exact guard_contract taken peak skipped
  | loop invariant terminal _ step => exact trips_contract _ invariant terminal step _
  | call body => exact body
  | counted invariant peak _ step =>
      simp only [paths, List.range_eq_range']
      convert range_contract _ invariant peak step 0 _ using 1
      simp
  | weaken _ enter leave body => exact consequence body _ _ enter leave

/-- Close the composed execution using the canonical resource certificate. All shared service
capacities, supported operations, factory footprints and final obligations are still required. -/
theorem close {allowed : Language} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat}
    (body : Contract timing env bound allowed pre post)
    (initial : pre (Lifetimes.initial (VerifiedResources.dataInputs dataWidth))
      (Protocol.initial []))
    (returned : ∀ memory protocol, post memory protocol →
      VerifiedResources.closed memory = true ∧ Protocol.complete protocol = true)
    (admission : ∀ events, allowed events → ∀ ops, Reifies events ops →
      ops.all (VerifiedResources.supported env) = true ∧
      ops.all (VerifiedResources.factoryFits timing env factories) = true ∧
      MachineContract.check timing env supply bound ops
        (VerifiedResources.factoryDemand factories) = true) :
    ResourceFamily timing env supply factories dataWidth allowed := by
  intro events permitted
  obtain ⟨implementation, result⟩ := body _ _ initial events permitted
  obtain ⟨closed, complete⟩ := returned _ _ result
  obtain ⟨supported, factoryFits, capacity⟩ := admission events permitted _ implementation.reifies
  exact ⟨implementation.ops, implementation.reifies,
    ⟨ExecutionComposition.verified implementation.execution supported factoryFits
      closed complete capacity⟩⟩

#verify_clean empty_contract
#verify_clean of_implementation
#verify_clean sequence_contract
#verify_clean guard_contract
#verify_clean trips_contract
#verify_clean consequence
#verify_clean range_contract
#verify_clean assemble
#verify_clean close
end FormalRV.QParamSpecSys.GuardedStateAssembly
