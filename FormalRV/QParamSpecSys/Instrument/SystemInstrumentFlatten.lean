import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSequence
import FormalRV.QParamSpecSys.Execution.Lifetimes

/-! A successful strict flattening preserves the original branch-sensitive execution.
The local success premise prevents changing which error wins when branch lists are regrouped.
Unsupported control cannot be certified by this straight-line bridge. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentFlatten

open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentSequence

theorem run_flatten (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (program : SysProg) (ops : List SysOp) (flat : Lifetimes.flatten program = some ops)
    (leaves : ∀ op ∈ ops, Succeeds (leaf env offset op)) (state : State α) :
    run leaf calls env offset program state =
      run leaf calls env offset (Materialize.asProgram ops) state := by
  induction program generalizing ops state with
  | skip => simp only [Lifetimes.flatten, Option.some.injEq] at flat; subst ops; rfl
  | op op =>
    simp only [Lifetimes.flatten, Option.some.injEq] at flat
    subst ops
    obtain ⟨outputs, success⟩ := leaves op (by simp) state
    simp only [Materialize.asProgram, List.foldr_cons, List.foldr_nil, run, success,
      follow, collect_pure]
  | seq first second ihFirst ihSecond =>
    simp only [Lifetimes.flatten, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at flat
    obtain ⟨xs, hx, ys, hy, rfl⟩ := flat
    have lx : ∀ op ∈ xs, Succeeds (leaf env offset op) :=
      fun op member ↦ leaves op (List.mem_append_left _ member)
    have ly : ∀ op ∈ ys, Succeeds (leaf env offset op) :=
      fun op member ↦ leaves op (List.mem_append_right _ member)
    rw [program_append leaf calls env offset xs ys lx]
    change follow (run leaf calls env offset first state)
        (run leaf calls env offset second) = _
    rw [ihFirst xs hx lx state, funext (ihSecond ys hy ly)]
  | guard bands body ih => simp [Lifetimes.flatten] at flat
  | forRange name lo hi period body ih => simp [Lifetimes.flatten] at flat
  | call name args start => simp [Lifetimes.flatten] at flat

/-- A strictly flattened program never invokes either call handler. No success is assumed. -/
theorem calls_irrelevant (leaf : Leaf α) (ca cb : Calls α) (env : Environment) (offset : Nat)
    (program : SysProg) (ops : List SysOp) (flat : Lifetimes.flatten program = some ops)
    (state : State α) : run leaf ca env offset program state =
      run leaf cb env offset program state := by
  induction program generalizing ops state with
  | skip => rfl
  | op op => rfl
  | seq first second ihFirst ihSecond =>
    simp only [Lifetimes.flatten, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at flat
    obtain ⟨xs, hx, ys, hy, rfl⟩ := flat
    simp only [run, ihFirst xs hx, funext (ihSecond ys hy)]
  | guard bands body ih => simp [Lifetimes.flatten] at flat
  | forRange name lo hi period body ih => simp [Lifetimes.flatten] at flat
  | call name args start => simp [Lifetimes.flatten] at flat

#verify_clean run_flatten
#verify_clean calls_irrelevant

end FormalRV.QParamSpecSys.SystemInstrumentFlatten
