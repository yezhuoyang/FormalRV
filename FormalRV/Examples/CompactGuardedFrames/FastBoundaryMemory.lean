import FormalRV.Examples.CompactGuardedFrames.NamedCaller
import FormalRV.QParamSpecSys.CallLeases.ClosedCallMemoryFamilies

/-! A local two-call parallel frame and its symbolic repetition. The full private slot of
each call is reserved through return, independently of its guard choice. The four local
boundary events are checked once; iteration reuses the general changing-family theorem.
-/
namespace FormalRV.Examples.CompactGuardedFrames.FastBoundaryMemory
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open GuardedCallInterface CallMemory ClosedCallMemoryEpoch
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def inputs : List Lifetimes.Key := [(.data, 0), (.data, 1)]
def left (i : Nat) := (CellResources.interface 0 (2 * i) 0).summary []
def right (i : Nat) := (CellResources.interface 1 (2 * i + 1) 0).summary []
def actions (i : Nat) : List Action := [.call (left i), .call (right i)]
def final : State :=
  ⟨⟨[⟨(.data, 0), 3500⟩, ⟨(.data, 1), 3500⟩], 2, 3500⟩, [], 4⟩

theorem local_order (i : Nat) :
    CallMemory.events CellResources.env (actions i) =
      [.enter 0 (left i), .enter 1 (right i), .leave 0 (left i), .leave 1 (right i)] := by
  rw [CallMemory.events, StableSort.byTimeRank_eq]
  rfl

theorem local_run (i : Nat) :
    CallMemory.run CellResources.timing CellResources.env
      [.enter 0 (left i), .enter 1 (right i), .leave 0 (left i), .leave 1 (right i)]
      (CallMemory.initial inputs) = some final := by
  have apart : 2 * i ≠ 2 * i + 1 := by omega
  simp [CallMemory.run, CallMemory.step, CallMemory.transition, CallMemory.initial,
    CallMemory.demand, CallMemory.unprotected, Summary.valid, Summary.footprint,
    left, right, Interface.summary, CellResources.interface, CellResources.window,
    inputs, VerifiedResources.dataInputs, Lifetimes.initial, Lifetimes.available,
    Lifetimes.unique, final, apart, Ne.symm apart]

def local_certificate (i : Nat) :
    Certificate CellResources.timing CellResources.env (actions i) inputs where
  final := final
  executed := by rw [local_order]; exact local_run i
  uniqueInputs := by decide +kernel
  closed := rfl

theorem local_return (i : Nat) : Boundary inputs 3500 4 (local_certificate i).final := by
  refine ⟨⟨rfl, rfl, ?_, Nat.le_refl _, show 2 ≤ 4 by decide +kernel, Nat.le_refl _⟩,
    Nat.le_refl _, show 2 ≤ 4 by decide +kernel⟩
  intro lease member
  simp only [local_certificate, final, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact Nat.le_refl _

theorem every_count (n : Nat) :
    ∃ checked : Certificate CellResources.timing CellResources.env
        (CallMemoryIterations.actions
          (ClosedCallMemoryFamilies.body CellResources.env (fun i ↦ i * 3500) actions) n) inputs,
      Boundary inputs (n * 3500) 4 checked.final := by
  apply ClosedCallMemoryFamilies.certificate (fun i ↦ i * 3500)
    (fun _ _ h ↦ Nat.mul_le_mul_right _ h) rfl actions local_certificate
  · intro i
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left] using local_return i
  · intro i event member
    change event ∈ [.enter 0 (left i), .leave 0 (left i),
      .enter 1 (right i), .leave 1 (right i)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;>
      simp [Event.time, left, right, Interface.summary, CellResources.interface,
        CellResources.window, Nat.add_mul]

#verify_clean local_order
#verify_clean local_run
#verify_clean local_certificate
#verify_clean local_return
#verify_clean every_count
end FormalRV.Examples.CompactGuardedFrames.FastBoundaryMemory
