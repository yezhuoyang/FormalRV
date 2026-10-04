import FormalRV.QParamSpecSys.Instrument.SystemPathChoice

/-! Exact source-path indexing for repeated local calls. These rules only regroup occurrences;
they do not reorder instructions, enumerate guard combinations or interpret a callee body.
-/
namespace FormalRV.QParamSpecSys.CountedCallPaths
open SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false

theorem pairs {α : Type*} (body : Nat → List α) (count : Nat) :
    (List.range (2 * count)).flatMap body =
      (List.range count).flatMap (fun i ↦ body (2 * i) ++ body (2 * i + 1)) := by
  induction count with
  | zero => rfl
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        List.range_succ, List.range_succ]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, List.append_assoc]

theorem selected (languages : Nat → Language) (body : Nat → List Event)
    (localProof : ∀ i, languages i (body i)) (indices : List Nat) :
    trips languages indices (indices.flatMap body) := by
  induction indices with
  | nil => rfl
  | cons i rest ih => exact ⟨body i, rest.flatMap body, localProof i, ih, rfl⟩

#verify_clean pairs
#verify_clean selected
end FormalRV.QParamSpecSys.CountedCallPaths
