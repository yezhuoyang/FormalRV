import FormalRV.QParamSpecSys.CallMemory.CallMemoryIterations
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory

/-!
# Adjacent-order checks for memory traces

This module removes sorting from already ordered memory traces using linear adjacent-order evidence:
`after` and `check` are the checks, with `after_sound` and `check_sound`. `canonical` and
`primitive_canonical` give equality with the original stable time and rank ordering, including
equal-time ties.
-/
namespace FormalRV.QParamSpecSys.CallEventOrder
open FormalRV.System.SysProg CallMemory CallMemoryIterations
set_option autoImplicit false

def after (env : String → Nat) (prior : Event) : List Event → Bool
  | [] => true
  | event :: rest => decide (before env prior event) && after env event rest

def check (env : String → Nat) : List Event → Bool
  | [] => true
  | event :: rest => after env event rest

theorem after_sound (env : String → Nat) (prior : Event) (rest : List Event)
    (accepted : after env prior rest = true) :
    (∀ event ∈ rest, before env prior event) ∧ rest.Pairwise (before env) := by
  induction rest generalizing prior with
  | nil => simp
  | cons event rest ih =>
      simp only [after, Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨later, ordered⟩ := ih event accepted.2
      refine ⟨?_, List.pairwise_cons.mpr ⟨later, ordered⟩⟩
      intro item member
      rcases List.mem_cons.mp member with rfl | tail
      · exact accepted.1
      · have first := accepted.1
        have second := later item tail
        unfold before at *
        omega

theorem check_sound (env : String → Nat) (items : List Event)
    (accepted : check env items = true) : items.Pairwise (before env) := by
  cases items with
  | nil => exact List.Pairwise.nil
  | cons event rest => exact List.pairwise_cons.mpr (after_sound env event rest accepted)

/-- The original unsorted event list is retained exactly; tie order is never reconstructed. -/
theorem canonical (env : String → Nat) (actions : List Action)
    (accepted : check env (unsorted actions) = true) : events env actions = unsorted actions := by
  exact sorted_identity env _ (check_sound env _ accepted)

theorem primitive_canonical (env : String → Nat) (ops : List SysOp)
    (accepted : check env (ops.map Event.primitive) = true) :
    events env (ops.map Action.primitive) = ops.map Event.primitive := by
  rw [events, PrimitiveCallMemory.unsorted_primitives]
  exact sorted_identity env _ (check_sound env _ accepted)

#verify_clean after_sound
#verify_clean check_sound
#verify_clean canonical
#verify_clean primitive_canonical
end FormalRV.QParamSpecSys.CallEventOrder
