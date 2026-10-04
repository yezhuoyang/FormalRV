import FormalRV.QParamSpecSys.Instrument.SystemInstrument

/-! Exact sequencing laws for the existing instrument, including branch lists and failures.
They allow a proved live prefix to be composed with its remaining scheduled instructions. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentSequence

open FormalRV.QParamPPM.Instrument SystemInstrument

variable {α : Type*}

def Succeeds (step : Step α) : Prop := ∀ state, ∃ outputs, step state = .ok outputs

theorem collect_append (step : Step α) (xs ys : List (State α)) :
    collect step (xs ++ ys) =
      match collect step xs with
      | .error reason => .error reason
      | .ok left => match collect step ys with
        | .error reason => .error reason
        | .ok right => .ok (left ++ right) := by
  induction xs with
  | nil => simp only [List.nil_append, collect]; cases collect step ys <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, collect, ih]
    cases step x <;> cases collect step xs <;> cases collect step ys <;> simp [List.append_assoc]

theorem collect_pure (states : List (State α)) : collect pureStep states = .ok states := by
  induction states with
  | nil => rfl
  | cons state states ih => simp [collect, pureStep, ih]

theorem collect_succeeds (step : Step α) (success : Succeeds step) (states : List (State α)) :
    ∃ outputs, collect step states = .ok outputs := by
  induction states with
  | nil => exact ⟨[], rfl⟩
  | cons state states ih =>
    obtain ⟨head, hh⟩ := success state
    obtain ⟨tail, ht⟩ := ih
    exact ⟨head ++ tail, by simp only [collect, hh, ht]⟩

theorem collect_follow (a b : Step α) (success : Succeeds a) (states : List (State α)) :
    collect (fun state ↦ follow (a state) b) states = follow (collect a states) b := by
  induction states with
  | nil => rfl
  | cons state states ih =>
    obtain ⟨outputs, first⟩ := success state
    obtain ⟨rest, tail⟩ := collect_succeeds a success states
    simp only [collect, ih, first, tail]
    simp only [follow, collect_append]
    cases collect b outputs <;> cases collect b rest <;> rfl

theorem follow_assoc (states : Result α) (a b : Step α) (success : Succeeds a) :
    follow (follow states a) b = follow states (fun state ↦ follow (a state) b) := by
  cases states with
  | error reason => rfl
  | ok states => exact (collect_follow a b success states).symm

theorem program_succeeds (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (ops : List FormalRV.System.SysProg.SysOp)
    (leaves : ∀ op ∈ ops, Succeeds (leaf env offset op)) :
    Succeeds (run leaf calls env offset (Materialize.asProgram ops)) := by
  induction ops with
  | nil => exact fun state ↦ ⟨[state], rfl⟩
  | cons op ops ih =>
    intro state
    obtain ⟨head, hh⟩ := leaves op (by simp) state
    obtain ⟨outputs, ho⟩ := collect_succeeds _
      (ih (fun next member ↦ leaves next (by simp [member]))) head
    exact ⟨outputs, by simpa only [Materialize.asProgram, List.foldr_cons, run,
      hh, follow] using ho⟩

theorem program_append (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (xs ys : List FormalRV.System.SysProg.SysOp)
    (leaves : ∀ op ∈ xs, Succeeds (leaf env offset op)) (state : State α) :
    run leaf calls env offset (Materialize.asProgram (xs ++ ys)) state =
      follow (run leaf calls env offset (Materialize.asProgram xs) state)
        (run leaf calls env offset (Materialize.asProgram ys)) := by
  induction xs generalizing state with
  | nil =>
    simp only [List.nil_append, Materialize.asProgram, List.foldr_nil, run,
      pureStep, follow, collect, List.append_nil]
    split <;> assumption
  | cons op xs ih =>
    simp only [List.cons_append, Materialize.asProgram, List.foldr_cons, run]
    change follow (leaf env offset op state)
        (run leaf calls env offset (Materialize.asProgram (xs ++ ys))) =
      follow (follow (leaf env offset op state)
        (run leaf calls env offset (Materialize.asProgram xs)))
          (run leaf calls env offset (Materialize.asProgram ys))
    rw [follow_assoc _ _ _ (program_succeeds leaf calls env offset xs
      (fun next member ↦ leaves next (by simp [member])))]
    congr 1
    funext next
    exact ih (fun op member ↦ leaves op (by simp [member])) next

/-- Regrouping failed branch computations can report a different first error. -/
theorem failure_order_counterexample :
    let states : List (State Bool) := [⟨false, fun _ _ ↦ false⟩, ⟨true, fun _ _ ↦ false⟩]
    let a : Step Bool := fun s ↦ if s.quantum then .error .unsupportedLeaf else .ok [s]
    let b : Step Bool := fun _ ↦ .error (.callFuel "later")
    follow (collect a states) b = .error .unsupportedLeaf ∧
      collect (fun s ↦ follow (a s) b) states = .error (.callFuel "later") := by
  constructor <;> rfl

#verify_clean collect_append
#verify_clean collect_pure
#verify_clean collect_succeeds
#verify_clean collect_follow
#verify_clean follow_assoc
#verify_clean program_succeeds
#verify_clean program_append
#verify_clean failure_order_counterexample

end FormalRV.QParamSpecSys.SystemInstrumentSequence
