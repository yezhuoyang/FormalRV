import FormalRV.QParamSpecSys.CallMemory.CallMemoryRules

/-! Quantitative postconditions for the existing opaque-memory Hoare rules. A witnessed peak
survives every later phase. A loop needs one local peak witness and an invariant, not an unrolled
list of allocation states. These are reservation-memory facts; they do not assert a physical
qubit lower bound for independently rescheduled instructions. -/
namespace FormalRV.QParamSpecSys.CallMemoryPeakRules
open FormalRV.System.SysProg CallMemory CallMemoryRules CallMemoryClosedFamily Lifetimes
set_option autoImplicit false

theorem retain_peak {timing : SysParams} {env : String → Nat} {events : List Event}
    {pre post : CallMemory.State → Prop} (floor : Nat)
    (saved : Triple timing env events pre post) :
    Triple timing env events (fun state ↦ pre state ∧ floor ≤ state.peak)
      (fun state ↦ post state ∧ floor ≤ state.peak) := by
  intro before incoming
  obtain ⟨after, ran, final⟩ := saved before incoming.1
  exact ⟨after, ran, final, incoming.2.trans (CallMemory.run_peak_mono ran)⟩

theorem closed_call_peak {timing : SysParams} {env : String → Nat} {id : Nat}
    {inputs : List Key} {entry bound : Nat} {summary : Summary} {before after : CallMemory.State}
    (incoming : Closed inputs entry bound before) (scope : Scope inputs summary)
    (later : entry ≤ summary.start)
    (ran : CallMemory.run timing env [.enter id summary, .leave id summary] before = some after) :
    after.peak = max before.peak (inputs.length + summary.privateSlots) := by
  have same := Option.some.inj (ran.symm.trans (roundtrip timing env id incoming scope later))
  rw [same]
  change max before.peak (before.outside.live.length + summary.privateSlots) = _
  rw [input_length incoming]

/-- One phase's quantitative contract gives the complete loop's peak floor. -/
theorem loop_peak {timing : SysParams} {env : String → Nat}
    (body : Nat → List Event) (invariant : Nat → CallMemory.State → Prop)
    (count hit floor : Nat) (inside : hit < count)
    (steps : ∀ i, i < count →
      Triple timing env (body i) (invariant i) (invariant (i+1)))
    (witness : ∀ before after, invariant hit before →
      CallMemory.run timing env (body hit) before = some after → floor ≤ after.peak) :
    Triple timing env ((List.range count).flatMap body) (invariant 0)
      (fun state ↦ invariant count state ∧ floor ≤ state.peak) := by
  let strengthened := fun i state ↦ invariant i state ∧ (hit < i → floor ≤ state.peak)
  have localRun : ∀ i, i < count →
      Triple timing env (body i) (strengthened i) (strengthened (i+1)) := by
    intro i legal before incoming
    obtain ⟨after, ran, final⟩ := steps i legal before incoming.1
    refine ⟨after, ran, final, ?_⟩
    intro passed
    by_cases now : hit = i
    · subst hit
      exact witness before after incoming.1 ran
    · exact (incoming.2 (by omega)).trans (CallMemory.run_peak_mono ran)
  intro before incoming
  obtain ⟨after, ran, final, peak⟩ := CallMemoryRules.iterate body strengthened count localRun
    before ⟨incoming, by omega⟩
  exact ⟨after, ran, final, peak inside⟩

#verify_clean retain_peak
#verify_clean closed_call_peak
#verify_clean loop_peak
end FormalRV.QParamSpecSys.CallMemoryPeakRules
