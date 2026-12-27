import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory

/-!
# Lifetime execution from a primitive memory certificate

This module recovers physical lifetime execution from an accepted primitive memory certificate:
`step_eq`, `run_eq`, `run_iff`, `to_lifetime`, `final_eq` and `peak_eq`. The equations include rejection
and preserve every lease, readiness time, clock and peak. They do not apply to a stream containing opaque
call entry or return events.
-/
namespace FormalRV.QParamSpecSys.PrimitiveCallMemory
open FormalRV.System.SysProg
set_option autoImplicit false

theorem step_eq (timing : SysParams) (env : String → Nat)
    (before : Lifetimes.Ledger) (op : SysOp) :
    CallMemory.step timing env (state before) (.primitive op) =
      (Lifetimes.step timing env before op).map state := by
  cases accepted : Lifetimes.step timing env before op with
  | none =>
      simp [CallMemory.step, CallMemory.transition, CallMemory.unprotected, state, accepted]
  | some after => simpa only [Option.map_some] using! step accepted

theorem run_eq (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) (before : Lifetimes.Ledger) :
    CallMemory.run timing env (ops.map CallMemory.Event.primitive) (state before) =
      (Lifetimes.run timing env ops before).map state := by
  induction ops generalizing before with
  | nil => rfl
  | cons op ops ih =>
      simp only [List.map_cons, CallMemory.run, step_eq, Lifetimes.run]
      cases accepted : Lifetimes.step timing env before op with
      | none => rfl
      | some middle => simpa only [Option.map_some, Option.bind_some] using! ih middle

/-- The exact state equation prevents treating a memory peak or open frame as a physical ledger. -/
theorem run_iff (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) (before : Lifetimes.Ledger) (after : CallMemory.State) :
    CallMemory.run timing env (ops.map CallMemory.Event.primitive) (state before) = some after ↔
      Lifetimes.run timing env ops before = some after.outside ∧
        after = state after.outside := by
  rw [run_eq]
  constructor
  · intro accepted
    obtain ⟨ledger, ran, same⟩ := Option.map_eq_some_iff.mp accepted
    cases same
    exact ⟨ran, rfl⟩
  · rintro ⟨ran, same⟩
    rw [ran, Option.map_some, ← same]

/-- Reuse the original sorted primitive run, with its original inputs and final physical state. -/
theorem to_lifetime {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive) inputs) :
    Lifetimes.run timing env (CallLifetimeContract.ordered env ops) (Lifetimes.initial inputs) =
      some memory.final.outside := by
  have accepted := memory.executed
  rw [events_primitives] at accepted
  exact ((run_iff timing env _ _ _).mp accepted).1

theorem final_eq {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive) inputs) :
    memory.final = state memory.final.outside := by
  have accepted := memory.executed
  rw [events_primitives] at accepted
  exact ((run_iff timing env _ _ _).mp accepted).2

theorem peak_eq {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive) inputs) :
    memory.final.peak = memory.final.outside.peak :=
  congrArg CallMemory.State.peak (final_eq memory)

#verify_clean step_eq
#verify_clean run_eq
#verify_clean run_iff
#verify_clean to_lifetime
#verify_clean final_eq
#verify_clean peak_eq
end FormalRV.QParamSpecSys.PrimitiveCallMemory
