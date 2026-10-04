import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths

/-! Recover one choice per actual loop occurrence from a scoped path. This is a proof of
existence for the given path, not enumeration of branch assignments or a runtime path evaluator.
-/
namespace FormalRV.QParamSpecSys.SystemPathChoice
open SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false

theorem trips {Choice : Type*} [Inhabited Choice]
    (allowed : Nat → Language) (body : Nat → Choice → List Event)
    (localChoice : ∀ i trace, allowed i trace → ∃ choice, trace = body i choice)
    (indices : List Nat) (distinct : indices.Nodup) (trace : List Event)
    (permitted : SystemInstrumentPaths.trips allowed indices trace) :
    ∃ choices : Nat → Choice, trace = indices.flatMap (fun i ↦ body i (choices i)) := by
  induction indices generalizing trace with
  | nil => exact ⟨fun _ ↦ default, permitted⟩
  | cons i rest ih =>
      obtain ⟨a, b, first, tail, rfl⟩ := permitted
      obtain ⟨choice, rfl⟩ := localChoice i a first
      obtain ⟨choices, rfl⟩ := ih distinct.tail b tail
      refine ⟨fun j ↦ if j = i then choice else choices j, ?_⟩
      simp only [List.flatMap_cons, if_pos rfl]
      apply congrArg (body i choice ++ ·)
      apply List.flatMap_congr
      intro j member
      have different : j ≠ i := by
        intro equal
        exact (List.nodup_cons.mp distinct).1 (equal ▸ member)
      simp only [if_neg different]

#verify_clean trips
end FormalRV.QParamSpecSys.SystemPathChoice
