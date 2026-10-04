import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSequence
import Mathlib.Data.Multiset.Bind

/-! Branch permutation for the existing instrument. Multisets retain every complete state,
including records, zero quantum matrices and multiplicities. Errors retain their exact identity.
Only proved-successful steps may be lifted through unordered collections of input branches. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentOutcomes

set_option autoImplicit false

open FormalRV.QParamPPM.Instrument SystemInstrumentSequence

variable {α : Type*}

abbrev BagResult (α : Type*) := Except Error (Multiset (State α))

def unordered : Result α → BagResult α
  | .error reason => .error reason
  | .ok states => .ok (states : Multiset (State α))

theorem unordered_ok_iff (xs ys : List (State α)) :
    unordered (.ok xs) = unordered (.ok ys) ↔ xs.Perm ys := by
  simp only [unordered, Except.ok.injEq, Multiset.coe_eq_coe]

theorem preserves_length (xs ys : List (State α))
    (same : unordered (.ok xs) = unordered (.ok ys)) : xs.length = ys.length :=
  ((unordered_ok_iff xs ys).mp same).length_eq

noncomputable def outputs (step : Step α) (success : Succeeds step) (state : State α) :=
  Classical.choose (success state)

theorem outputs_spec (step : Step α) (success : Succeeds step) (state : State α) :
    step state = .ok (outputs step success state) := Classical.choose_spec (success state)

theorem collect_outputs (step : Step α) (success : Succeeds step) (states : List (State α)) :
    collect step states = .ok (states.flatMap (outputs step success)) := by
  induction states with
  | nil => rfl
  | cons state states ih => simp only [collect, outputs_spec step success state, ih,
      List.flatMap_cons]

noncomputable def advance (step : Step α) (success : Succeeds step) : BagResult α → BagResult α
  | .error reason => .error reason
  | .ok states => .ok (states.bind (fun state ↦ (outputs step success state : Multiset (State α))))

theorem unordered_follow (step : Step α) (success : Succeeds step) (result : Result α) :
    unordered (follow result step) = advance step success (unordered result) := by
  cases result with
  | error => rfl
  | ok states =>
    simp only [follow, collect_outputs step success, unordered, advance, Multiset.coe_bind]

theorem unordered_pair (first second : Step α) (hf : Succeeds first) (hs : Succeeds second)
    (state : State α) :
    unordered (follow (first state) second) =
      .ok ((outputs first hf state : Multiset (State α)).bind
        (fun next ↦ (outputs second hs next : Multiset (State α)))) := by
  rw [unordered_follow, outputs_spec first hf]
  rfl

/-- The local obligation compares complete branches, not just total mass or a reduced state. -/
def Commutes (first second : Step α) : Prop :=
  ∀ state, unordered (follow (first state) second) = unordered (follow (second state) first)

theorem advance_commute (first second : Step α) (hf : Succeeds first) (hs : Succeeds second)
    (commutes : Commutes first second) :
    Function.Commute (advance first hf) (advance second hs) := by
  intro result
  cases result with
  | error => rfl
  | ok states =>
    simp only [advance, Multiset.bind_assoc]
    congr 1
    apply Multiset.bind_congr
    intro state _
    have h := commutes state
    rw [unordered_pair first second hf hs, unordered_pair second first hs hf] at h
    exact (Except.ok.inj h).symm

#verify_clean unordered_ok_iff
#verify_clean preserves_length
#verify_clean outputs_spec
#verify_clean collect_outputs
#verify_clean unordered_follow
#verify_clean unordered_pair
#verify_clean advance_commute

end FormalRV.QParamSpecSys.SystemInstrumentOutcomes
