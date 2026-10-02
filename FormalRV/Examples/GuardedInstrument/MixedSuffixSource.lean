import FormalRV.Examples.GuardedInstrument.MixedSuffixAssembly

/-! Link the mixed assembler to successful executions of the actual parsed source.
The source-language proof is independent of resource admission and primitive semantics;
it does not assume a whole-program checker has accepted the resulting trace. -/
namespace FormalRV.Examples.GuardedInstrument.MixedSuffixSource
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentPaths SystemInstrumentTrace
open MixedSuffixAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem singleton_trips (item : Nat → Event) (indices : List Nat) (events : List Event)
    (permitted : trips (fun i trace ↦ trace = [item i]) indices events) :
    events = indices.map item := by
  induction indices generalizing events with
  | nil => exact permitted
  | cons i indices ih =>
      obtain ⟨head, tail, rfl, rest, rfl⟩ := permitted
      rw [ih tail rest]
      rfl

theorem suffix_produces {α : Type*} (original : Leaf α) (n i : Nat) :
    Produces (tailLanguage n i) (runIndices (fun j ↦ leaf original
      (Materialize.envOf [("j", j), ("i", i), ("n", n)]) (250 * j) rawTail)
        (List.range (count i))) := by
  apply produces_mono (trips_produce _
    (fun j events ↦ events = [⟨Materialize.envOf [("j", j), ("i", i), ("n", n)],
      250 * j, rawTail⟩]) _ (fun j _ ↦ leaf_produces original _ _ _))
  intro events permitted
  exact singleton_trips _ _ events permitted

theorem batch_produces {α : Type*} (original : Leaf α) (n i : Nat) :
    Produces (callLanguage n i) (runIndices (fun j ↦
      run (leaf original) (fun name _ _ _ ↦ .error (.callFuel name))
        (PotentialSSA.localScope n (2 * i + j)) (ticks i + 2000 * j) PotentialSSA.senseBody)
      (List.range 2)) := by
  apply trips_produce
  intro j _
  have dead : ∀ name args start, Produces (NestedState.noCalls name args start)
      ((fun name _ _ _ ↦ .error (.callFuel name)) name args start : Step (α × List Event)) := by
    intro name args start state outputs impossible
    cases impossible
  simpa only [NestedState.senseLanguage, Nat.mul_comm] using run_produces original _
    NestedState.noCalls dead (PotentialSSA.localScope n (2 * i + j))
      (ticks i + 2000 * j) PotentialSSA.senseBody

theorem source_produces {α : Type*} (original : Leaf α) (n : Nat) :
    Produces (programLanguage n)
      (execute (leaf original) source.gadgets [("n", n)] 2
        (PotentialSSA.scope n) 0 source.body) := by
  change Produces (programLanguage n) (runIndices (fun i ↦ fun state ↦ follow
    (runIndices (fun j ↦ run (leaf original) (fun name _ _ _ ↦ .error (.callFuel name))
      (PotentialSSA.localScope n (2 * (0 + i) + (0 + j)))
      ((0 + i * 0 + ticks (0 + i)) + j * 2000 + 0) PotentialSSA.senseBody)
      (List.range 2) state)
    (runIndices (fun j ↦ leaf original
      (bind (bind (PotentialSSA.scope n) "i" (0 + i)) "j" (0 + j))
      ((0 + i * 0) + j * 250) rawTail) (List.range (count (0 + i))))) (List.range n))
  apply trips_produce
  intro i _
  apply sequence_produces
  · simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_comm] using
      batch_produces original n i
  · have scopes (j : Nat) : bind (bind (PotentialSSA.scope n) "i" i) "j" j =
        Materialize.envOf [("j", j), ("i", i), ("n", n)] := by
      funext key
      by_cases hj : key = "j"
      · subst key; rfl
      by_cases hi : key = "i"
      · subst key; rfl
      by_cases hn : key = "n"
      · subst key; rfl
      simp [SystemInstrument.bind, PotentialSSA.scope, Materialize.envOf, hj, hi, hn,
        Ne.symm hj, Ne.symm hi, Ne.symm hn]
    simpa only [scopes, Nat.zero_add, Nat.mul_zero, Nat.mul_comm] using
      suffix_produces original n i

theorem successful_source_assembly {α : Type*} (original : Leaf α) (n : Nat)
    (state : State α) (outputs : List (State (α × List Event)))
    (executed : execute (leaf original) source.gadgets [("n", n)] 2
      (PotentialSSA.scope n) 0 source.body (attach [] state) = .ok outputs)
    (next : State (α × List Event)) (member : next ∈ outputs) :
    ∃ groups : List (GadgetServices.CertifiedGroup NestedState.timing NestedState.env
        (VerifiedResources.factoryDemand [])),
      Reifies next.quantum.2 (groups.flatMap GadgetServices.CertifiedGroup.ops) ∧
      ReservationAdmission.parentFits groups ⟨0, ticks n, NestedServices.profile⟩ = true ∧
      ∃ memory : CallMemory.Certificate NestedState.timing NestedState.env
          (CallMemoryIterations.actions (ClosedMixedCallFamily.actions
            (GuardedMixedCallAssembly.summaries interfaces) tailOps) n) [(.data, 0)],
        memory.final.peak ≤ 1 ∧
        memory.final.outside.live.map Lifetimes.Lease.key = [(.data, 0)] := by
  obtain ⟨delta, permitted, history⟩ := source_produces original n _ _ executed next member
  have same : next.quantum.2 = delta := by simpa only [attach, List.nil_append] using history
  obtain ⟨calls, _, reified, reserved, memory, peak, returned⟩ :=
    assembled n next.quantum.2 (same ▸ permitted)
  exact ⟨GuardedMixedCallAssembly.interleave suffix (List.range n) calls,
    reified, reserved, memory, peak, returned⟩

#verify_clean singleton_trips
#verify_clean suffix_produces
#verify_clean batch_produces
#verify_clean source_produces
#verify_clean successful_source_assembly
end FormalRV.Examples.GuardedInstrument.MixedSuffixSource
