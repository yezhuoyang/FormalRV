import FormalRV.QParamSpecSys.Execution.ProtocolFrameExecution
import FormalRV.QParamSpecSys.Execution.ProtocolInterleaving

/-! Reuse local protocol proofs with historical records and route tokens. Foreign records are
untouched; routes are retained until the actual canonical instructions invalidate them. Unlike
an unchanged frame, this rule permits sequential calls to route the same borrowed qubits again.
It supplies no ownership, scheduling, service or quantum-correctness assumption. -/
namespace FormalRV.QParamSpecSys.ProtocolHistory
open FormalRV.System.SysProg Protocol ProtocolFraming
set_option autoImplicit false
set_option maxHeartbeats 2400000

def RecordsSeparate (env : String → Nat) (foreign : State) (op : SysOp) : Prop :=
  ∀ record ∈ foreign.records, record.key ∉ traffic env op

def retained (env : String → Nat) (ops : List SysOp) (foreign : State) : State :=
  {foreign with routes := foreign.routes.filter (fun route ↦
    ops.all (fun op ↦ !route.keys.any (invalidates env op).contains))}

theorem retained_nil (env : String → Nat) (foreign : State) : retained env [] foreign = foreign := by
  simp [retained]

theorem retained_cons (env : String → Nat) (op : SysOp) (ops : List SysOp) (foreign : State) :
    retained env (op :: ops) foreign = retained env ops (retained env [op] foreign) := by
  simp [retained, List.filter_filter, Bool.and_comm]

theorem valid_extra_routes {env : String → Nat} {state : State} {op : SysOp}
    (extra : List Route) (valid : validStep env state op = true) :
    validStep env {state with routes := extra ++ state.routes} op = true := by
  simp only [validStep, Bool.and_eq_true] at valid ⊢
  refine ⟨⟨?_, valid.1.2⟩, valid.2⟩
  have original := valid.1.1
  cases kind : op.kind <;> simp only [routeOK, kind] at original ⊢
  all_goals try exact original
  simp only [Bool.and_eq_true] at original ⊢
  refine ⟨original.1, ?_⟩
  simp only [routeReady, List.any_append] at original ⊢
  simp only [original.2, Bool.or_true]

theorem valid_history {env : String → Nat} {foreign localState : State} {op : SysOp}
    (separate : RecordsSeparate env foreign op) (valid : validStep env localState op = true) :
    validStep env (framed foreign localState) op = true := by
  have recordOnly : Separate env {foreign with routes := []} op :=
    ⟨separate, by simp⟩
  exact valid_extra_routes foreign.routes (valid_framed recordOnly valid)

theorem advance_history (timing : SysParams) (env : String → Nat)
    (foreign localState : State) (op : SysOp) (separate : RecordsSeparate env foreign op) :
    advance timing env (framed foreign localState) op =
      framed (retained env [op] foreign) (advance timing env localState op) := by
  have recordOnly : Separate env {foreign with routes := []} op := ⟨separate, by simp⟩
  have records := congrArg State.records
    (advance_framed timing env {foreign with routes := []} localState op recordOnly)
  change (⟨_, _, _⟩ : State) = ⟨_, _, _⟩
  congr 1
  cases kind : op.kind <;>
    simp [advance, framed, retained, invalidates, kind, List.filter_append, List.append_assoc]

theorem step_history {timing : SysParams} {env : String → Nat}
    {before after foreign : State} {op : SysOp}
    (accepted : step timing env before op = some after)
    (separate : RecordsSeparate env foreign op) :
    step timing env (framed foreign before) op =
      some (framed (retained env [op] foreign) after) := by
  rw [step, valid_history separate (step_valid accepted)]
  simp only [↓reduceIte, advance_history timing env foreign before op separate,
    ← step_eq_advance accepted]

theorem run_history {timing : SysParams} {env : String → Nat}
    {before after foreign : State} {ops : List SysOp}
    (accepted : run timing env ops before = some after)
    (separate : ∀ op ∈ ops, RecordsSeparate env foreign op) :
    run timing env ops (framed foreign before) =
      some (framed (retained env ops foreign) after) := by
  induction ops generalizing before foreign with
  | nil => cases Option.some.inj accepted; rw [retained_nil]; rfl
  | cons op ops ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp accepted
    rw [run, step_history first (separate op (by simp)), Option.bind_some]
    rw [retained_cons env op ops foreign]
    exact ih (foreign := retained env [op] foreign) rest
      (fun child member ↦ separate child (List.mem_cons_of_mem _ member))

theorem complete_history (env : String → Nat) (ops : List SysOp) (foreign after : State) :
    complete (framed (retained env ops foreign) after) =
      (complete foreign && complete after) := by
  simp [complete, framed, retained, List.all_append]

/-- An earlier caller clock is accepted; it is overwritten by the first real instruction.
An empty body is excluded because it must retain the actual caller clock. -/
theorem run_earlier_clock {timing : SysParams} {env : String → Nat}
    {before after : State} {ops : List SysOp} (clock : Nat)
    (accepted : run timing env ops before = some after) (nonempty : ops ≠ [])
    (earlier : clock ≤ before.lastStart) :
    run timing env ops {before with lastStart := clock} = some after := by
  cases ops with
  | nil => exact False.elim (nonempty rfl)
  | cons op ops =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp accepted
    have valid := step_valid first
    have start : before.lastStart ≤ op.startAt.toNs env := by
      have parts := valid
      simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at parts
      exact parts.2
    have updated : validStep env {before with lastStart := clock} op = true :=
      ProtocolInterleaving.valid_of_partition (localState := before)
        (global := {before with lastStart := clock}) (List.Perm.refl _) (List.Perm.refl _)
        valid (earlier.trans start)
    have same : advance timing env {before with lastStart := clock} op =
        advance timing env before op := rfl
    rw [run, step, updated]
    simpa only [↓reduceIte, Option.bind_some, same, ← step_eq_advance first] using rest

/-- A self-contained gadget can enter directly from an earlier caller's actual history.
The statement carries every old record and exactly the surviving old route capabilities. -/
theorem run_empty_entry {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {after foreign : State} {epoch : Nat}
    (accepted : run timing env ops ⟨[], [], epoch⟩ = some after)
    (separate : ∀ op ∈ ops, RecordsSeparate env foreign op)
    (nonempty : ops ≠ []) (clock : foreign.lastStart ≤ epoch) :
    run timing env ops foreign = some (framed (retained env ops foreign) after) := by
  have lifted := run_history accepted separate
  have actual := run_earlier_clock foreign.lastStart lifted nonempty clock
  simpa only [framed, List.append_nil] using actual

#verify_clean retained_nil
#verify_clean retained_cons
#verify_clean valid_extra_routes
#verify_clean valid_history
#verify_clean advance_history
#verify_clean step_history
#verify_clean run_history
#verify_clean complete_history
#verify_clean run_earlier_clock
#verify_clean run_empty_entry
end FormalRV.QParamSpecSys.ProtocolHistory
