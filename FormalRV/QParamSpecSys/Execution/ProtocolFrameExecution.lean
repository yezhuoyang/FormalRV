import FormalRV.QParamSpecSys.Execution.ProtocolFraming

/-! Lift an existing local protocol run through an unchanged foreign record/route frame.
The one-step rules retain exact ready and decoded timestamps. No global replay is required. -/
namespace FormalRV.QParamSpecSys.ProtocolFraming
open FormalRV.System.SysProg Protocol
set_option autoImplicit false

theorem step_framed {timing : SysParams} {env : String → Nat}
    {before after foreign : State} {op : SysOp}
    (accepted : step timing env before op = some after) (separate : Separate env foreign op) :
    step timing env (framed foreign before) op = some (framed foreign after) := by
  rw [step, valid_framed separate (step_valid accepted)]
  simp only [↓reduceIte, advance_framed timing env foreign before op separate,
    ← step_eq_advance accepted]

/-- A local proof may be reused with arbitrarily many unrelated historical records and routes. -/
theorem run_framed {timing : SysParams} {env : String → Nat}
    {before after foreign : State} {ops : List SysOp}
    (accepted : run timing env ops before = some after)
    (separate : ∀ op ∈ ops, Separate env foreign op) :
    run timing env ops (framed foreign before) = some (framed foreign after) := by
  induction ops generalizing before with
  | nil => cases Option.some.inj accepted; rfl
  | cons op ops ih =>
      obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp accepted
      have placed := step_framed first (separate op (by simp))
      simp only [run, placed, Option.bind_some]
      exact ih rest (fun child member ↦ separate child (by simp [member]))

#verify_clean step_framed
#verify_clean run_framed
end FormalRV.QParamSpecSys.ProtocolFraming
