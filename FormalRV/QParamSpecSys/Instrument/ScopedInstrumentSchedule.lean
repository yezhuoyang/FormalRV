import FormalRV.QParamSpecSys.Instrument.SystemInstrumentScheduled
import FormalRV.QParamSpecSys.Instrument.SystemGuardCommutation

/-! Scheduling whole source scopes with local quantum contracts. A scope may contain guards,
loops or opaque calls. Its decision points remain inside its source tree; the caller never
enumerates its branches. Resource legality is a separate obligation. Local success prevents
reassociation from changing which error wins, and only reversed scope pairs must commute.
-/
namespace FormalRV.QParamSpecSys.ScopedInstrumentSchedule
open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentSequence SystemInstrumentOutcomes
set_option autoImplicit false
variable {α : Type*}

def sequence (blocks : List SysProg) : SysProg := blocks.foldr SysProg.seq .skip

theorem follow_sequence (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (blocks : List SysProg)
    (success : ∀ block ∈ blocks, Succeeds (run leaf calls env offset block))
    (initial : Result α) :
    follow initial (run leaf calls env offset (sequence blocks)) =
      blocks.foldl (fun result block ↦ follow result (run leaf calls env offset block))
        initial := by
  induction blocks generalizing initial with
  | nil => cases initial <;> simp [sequence, run, follow, collect_pure]
  | cons block blocks ih =>
      change follow initial (fun state ↦ follow (run leaf calls env offset block state)
        (run leaf calls env offset (sequence blocks))) = _
      rw [← follow_assoc initial _ _ (success block (by simp))]
      exact ih (fun next member ↦ success next (by simp [member])) _

theorem run_sequence (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (blocks : List SysProg)
    (success : ∀ block ∈ blocks, Succeeds (run leaf calls env offset block)) (state : State α) :
    run leaf calls env offset (sequence blocks) state =
      blocks.foldl (fun result block ↦ follow result (run leaf calls env offset block))
        (.ok [state]) := by
  have result := follow_sequence leaf calls env offset blocks success (pureStep state)
  rw [SystemGuardCommutation.pure_before] at result
  exact result

theorem selected_fold {ι : Type} (leaf : Leaf α) (calls : Calls α) (env : Environment)
    (offset : Nat) (blocks : ι → SysProg) (order : List ι)
    (success : ∀ i, Succeeds (run leaf calls env offset (blocks i))) (state : State α) :
    unordered (run leaf calls env offset (sequence (order.map blocks)) state) =
      order.foldl (fun result i ↦ advance (run leaf calls env offset (blocks i)) (success i) result)
        (.ok {state}) := by
  rw [run_sequence leaf calls env offset _ (by
    intro block member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact success i)]
  simp only [List.foldl_map]
  exact SystemInstrumentScheduled.unordered_fold _ success order (.ok [state])

/-- Actual source scopes can be retimed by their local contracts before they are reordered.
Complete occurrence IDs retain repeated identical scopes and every branch multiplicity. -/
theorem scheduled (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (blocks : List SysProg) (output : Fin blocks.length → SysProg)
    (order : List (Fin blocks.length)) (complete : order.Perm (List.finRange blocks.length))
    (contracts : ∀ i, run leaf calls env offset (output i) =
      run leaf calls env offset (blocks.get i))
    (success : ∀ i, Succeeds (run leaf calls env offset (blocks.get i)))
    (reversed : order.Pairwise (fun i j ↦ j.val < i.val →
      Commutes (run leaf calls env offset (blocks.get i))
        (run leaf calls env offset (blocks.get j)))) (state : State α) :
    unordered (run leaf calls env offset (sequence (order.map output)) state) =
      unordered (run leaf calls env offset (sequence blocks) state) := by
  have outputSuccess : ∀ i, Succeeds (run leaf calls env offset (output i)) := by
    intro i
    rw [contracts]
    exact success i
  rw [selected_fold leaf calls env offset output order outputSuccess]
  simp only [contracts]
  have equal := IndexedCommutation.fold_eq_of_pairwise_reversals
    (fun (i j : Fin blocks.length) ↦ i.val < j.val)
    (fun i ↦ advance (run leaf calls env offset (blocks.get i)) (success i))
    complete (List.pairwise_lt_finRange blocks.length)
    (reversed.imp (fun {i j} reverse (less : j.val < i.val) ↦
      advance_commute _ _ (success i) (success j)
      (reverse less))) (.ok {state})
  rw [equal]
  have original := selected_fold leaf calls env offset blocks.get (List.finRange blocks.length)
    success state
  simpa only [List.map_get_finRange] using original.symm

#verify_clean follow_sequence
#verify_clean run_sequence
#verify_clean selected_fold
#verify_clean scheduled
end FormalRV.QParamSpecSys.ScopedInstrumentSchedule
