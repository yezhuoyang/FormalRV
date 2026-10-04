import FormalRV.QParamSpecSys.CallMemory.BorrowedInputAssembly

/-! Reverse accumulators avoid repeatedly copying complete opened/borrowed histories. The result
is exactly the original borrowed-input list, including order and duplicate elimination. Membership
tests are still linear in the opened history; this is not a worst-case linear-time inference claim. -/
namespace FormalRV.QParamSpecSys.BorrowedInputReverse
open BorrowedInputAssembly
set_option autoImplicit false

abbrev State := List Lifetimes.Key × List Lifetimes.Key

def forwardStep (state : State) (item : Footprint) : State :=
  (state.1 ++ item.opened,
    state.2 ++ item.required.filter (fun key ↦ !state.1.contains key))

def reversePair (state : State) : State := (state.1.reverse, state.2.reverse)

def reverseStep (state : State) (item : Footprint) : State :=
  (item.opened.reverse ++ state.1,
    (item.required.filter (fun key ↦ !state.1.contains key)).reverse ++ state.2)

def infer (items : List Footprint) : List Lifetimes.Key :=
  ((items.foldl reverseStep ([], [])).2.reverse).eraseDups

theorem step_exact (state : State) (item : Footprint) :
    reverseStep (reversePair state) item = reversePair (forwardStep state item) := by
  simp only [reverseStep, reversePair, forwardStep, List.contains_reverse, List.reverse_append]

/-- The accumulation optimization preserves exact first-use identities, not just their set. -/
theorem infer_eq (items : List Footprint) :
    infer items = BorrowedInputAssembly.infer items := by
  have fold := List.foldl_hom reversePair (l := items) (init := ([], [])) step_exact
  change items.foldl reverseStep ([], []) =
    reversePair (items.foldl forwardStep ([], [])) at fold
  change ((items.foldl reverseStep ([], [])).2.reverse).eraseDups =
    ((items.foldl forwardStep ([], [])).2).eraseDups
  rw [fold]
  simp only [reversePair, List.reverse_reverse]

#verify_clean step_exact
#verify_clean infer_eq
end FormalRV.QParamSpecSys.BorrowedInputReverse
