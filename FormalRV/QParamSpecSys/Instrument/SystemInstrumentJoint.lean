import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTransport

/-! Jointly faithful payload observations reconstruct the entire instrument result. A
nonempty observation family also observes records, list shape, branch order and exact errors. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentJoint

set_option autoImplicit false

open FormalRV.QParamPPM.Instrument SystemInstrumentTransport

variable {α β I : Type*} [Nonempty I]

theorem state_ext (f : I → α → β)
    (joint : ∀ x y, (∀ i, f i x = f i y) → x = y) (x y : State α)
    (same : ∀ i, stateMap (f i) x = stateMap (f i) y) : x = y := by
  have payload := joint x.quantum y.quantum
    (fun i ↦ congrArg State.quantum (same i))
  have records := congrArg State.records (same (Classical.choice inferInstance))
  cases x; cases y
  simp only [State.mk.injEq] at *
  exact ⟨payload, records⟩

theorem states_ext (f : I → α → β)
    (joint : ∀ x y, (∀ i, f i x = f i y) → x = y) (xs ys : List (State α))
    (same : ∀ i, xs.map (stateMap (f i)) = ys.map (stateMap (f i))) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have h := same (Classical.choice inferInstance)
    simpa using h
  | cons x xs ih =>
    cases ys with
    | nil => simpa using same (Classical.choice inferInstance)
    | cons y ys =>
      have both := fun i ↦ List.cons.inj (same i)
      exact congrArg₂ List.cons (state_ext f joint x y (fun i ↦ (both i).1))
        (ih ys (fun i ↦ (both i).2))

theorem result_ext (f : I → α → β)
    (joint : ∀ x y, (∀ i, f i x = f i y) → x = y) (x y : Result α)
    (same : ∀ i, resultMap (f i) x = resultMap (f i) y) : x = y := by
  cases x with
  | error reason =>
    cases y with
    | error other => exact congrArg Except.error (Except.error.inj
        (same (Classical.choice inferInstance)))
    | ok ys => cases same (Classical.choice inferInstance)
  | ok xs =>
    cases y with
    | error reason => cases same (Classical.choice inferInstance)
    | ok ys => exact congrArg Except.ok (states_ext f joint xs ys
        (fun i ↦ Except.ok.inj (same i)))

#verify_clean state_ext
#verify_clean states_ext
#verify_clean result_ext

end FormalRV.QParamSpecSys.SystemInstrumentJoint
