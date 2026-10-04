import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTrace
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentAudit

/-! A source-linked earliest-start fence. Calls expose only their start: every nested timestamp
is a nonnegative offset from that start. A successful traced execution preserves the fence;
the source check proves that imposing it does not change the original execution or its errors.
This supplies dependency ordering, not machine capacity or conditional ownership admission. -/
namespace FormalRV.QParamSpecSys.SystemScheduleFloor

set_option autoImplicit false
open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTransport SystemInstrumentConservation

variable {α : Type*}

def leaf (cut : Nat) (original : Leaf α) : Leaf α := fun env offset op ↦
  if cut ≤ offset + op.startAt.toNs env then original env offset op
  else fun _ ↦ .error .unsupportedLeaf

def check (cut : Nat) (env : Environment) (offset : Nat) (program : SysProg) : Bool :=
  SystemInstrumentAudit.check (fun scope base op ↦ decide (cut ≤ base + op.startAt.toNs scope))
    (fun _ _ start ↦ decide (cut ≤ start)) env offset program

/-- This symbolic rule proves arbitrarily large loop/call bodies without enumerating them. -/
theorem check_after (cut : Nat) (env : Environment) (offset : Nat) (program : SysProg)
    (after : cut ≤ offset) : check cut env offset program = true := by
  unfold check
  induction program generalizing env offset with
  | skip => rfl
  | op op => exact decide_eq_true (after.trans (Nat.le_add_right _ _))
  | seq a b ia ib => simp only [SystemInstrumentAudit.check, ia env offset after,
      ib env offset after, Bool.and_self]
  | guard bands body ih => exact ih env offset after
  | forRange name lo hi period body ih =>
    apply List.all_eq_true.mpr
    intro j _
    exact ih _ _ (after.trans (Nat.le_add_right _ _))
  | call name args start => exact decide_eq_true (after.trans (Nat.le_add_right _ _))

theorem run_after (cut : Nat) (original : Leaf α) (left right : Calls α)
    (calls : ∀ name args start, cut ≤ start → left name args start = right name args start)
    (env : Environment) (offset : Nat) (program : SysProg) (after : cut ≤ offset) :
    run (leaf cut original) left env offset program = run original right env offset program := by
  induction program generalizing env offset with
  | skip => rfl
  | op op => simp [run, leaf, Nat.le_trans after (Nat.le_add_right _ _)]
  | seq a b ia ib => simp only [run, ia env offset after, ib env offset after]
  | guard bands body ih => simp only [run, ih env offset after]
  | forRange name lo hi period body ih =>
    funext state
    change runIndices _ _ state = runIndices _ _ state
    congr 1
    funext j
    exact ih _ _ (by omega)
  | call name args start => exact calls name _ _ (by
      exact after.trans (Nat.le_add_right _ _))

/-- An opaque call cannot execute a primitive before its own absolute start. -/
theorem execute_after (cut : Nat) (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (after : cut ≤ offset) :
    execute (leaf cut original) gadgets globals fuel env offset program =
      execute original gadgets globals fuel env offset program := by
  induction fuel generalizing env offset program with
  | zero => exact run_after cut original _ _ (fun _ _ _ _ ↦ rfl) env offset program after
  | succ fuel ih =>
    apply run_after cut original _ _ _ env offset program after
    intro name args start late
    funext state
    split
    · rfl
    · split
      · exact congrFun (ih _ start _ late) state
      · rfl

theorem dispatch_after (cut : Nat) (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (name : String) (args : List Nat)
    (start : Nat) (after : cut ≤ start) :
    dispatch (leaf cut original) gadgets globals fuel name args start =
      dispatch original gadgets globals fuel name args start :=
  execute_after cut original gadgets globals fuel (fun _ ↦ 0) start
    (.call name (args.map FormalRV.QEC.Parametric.IdxExpr.lit) ⟨.lit 0, .ns⟩) after

/-- The existing source walk checks primitive starts and opaque call entries without expanding
callee bodies. Its loop obligations still inspect instantiated source iterations. -/
theorem checked (cut : Nat) (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (accepted : check cut env offset program = true) :
    execute (leaf cut original) gadgets globals fuel env offset program =
      execute original gadgets globals fuel env offset program := by
  rw [execute_eq_run_dispatch, execute_eq_run_dispatch]
  funext state
  have proof := SystemInstrumentAudit.run_checked id (leaf cut original) original
    (dispatch (leaf cut original) gadgets globals fuel)
    (dispatch original gadgets globals fuel)
    (fun scope base op ↦ decide (cut ≤ base + op.startAt.toNs scope))
    (fun _ _ start ↦ decide (cut ≤ start))
    (by
      intro scope base op good
      rw [leaf, if_pos (of_decide_eq_true good)]
      exact FormalRV.Compile.SystemNativeAgreement.self_transport _)
    (by
      intro name args start good
      rw [dispatch_after cut original gadgets globals fuel name args start
        (of_decide_eq_true good)]
      exact FormalRV.Compile.SystemNativeAgreement.self_transport _)
    env offset program accepted state
  rw [FormalRV.Compile.SystemNativeAgreement.result_id] at proof
  exact proof

def After (cut : Nat) (state : State (α × List SystemInstrumentTrace.Event)) : Prop :=
  ∀ event ∈ state.quantum.2, cut ≤ event.start

theorem leaf_preserves (cut : Nat) (original : Leaf α) (env : Environment)
    (offset : Nat) (op : SysOp) :
    StepContract (After cut) (leaf cut (SystemInstrumentTrace.leaf original) env offset op)
      (leaf cut (SystemInstrumentTrace.leaf original) env offset op) := by
  intro state before
  refine ⟨rfl, ?_⟩
  unfold leaf
  split
  · rename_i late
    unfold SystemInstrumentTrace.leaf SystemInstrumentTrace.record
    cases original env offset op (stateMap Prod.fst state) with
    | error reason => trivial
    | ok outputs =>
      intro next member
      obtain ⟨out, _, rfl⟩ := List.mem_map.mp member
      intro event seen
      rcases List.mem_append.mp seen with old | fresh
      · exact before event old
      · obtain rfl := List.mem_singleton.mp fresh
        exact late
  · trivial

/-- Success is an explicit premise; an error cannot stand in for a dependency certificate. -/
theorem checked_trace (cut : Nat) (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (accepted : check cut env offset program = true)
    (state : State (α × List SystemInstrumentTrace.Event)) (before : After cut state)
    (outputs : List (State (α × List SystemInstrumentTrace.Event)))
    (success : execute (SystemInstrumentTrace.leaf original) gadgets globals fuel env offset
      program state = .ok outputs) : ∀ next ∈ outputs, After cut next := by
  have invariant := execute_contract (After cut) _ _ gadgets globals
    (leaf_preserves cut original) fuel env offset program state before
  rw [checked cut (SystemInstrumentTrace.leaf original) gadgets globals fuel env offset
    program accepted, success] at invariant
  exact invariant.2

/-- Only the callee's delta must respect the fence; earlier caller history is retained.
The premise is successful physical execution, not a guessed or externally supplied trace. -/
theorem checked_delta (cut : Nat) (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (accepted : check cut env offset program = true)
    (state : State (α × List SystemInstrumentTrace.Event)) (outputs : List (State α))
    (success : execute original gadgets globals fuel env offset program
      (stateMap Prod.fst state) = .ok outputs) :
    ∃ delta : List (State (α × List SystemInstrumentTrace.Event)),
      execute (SystemInstrumentTrace.leaf original) gadgets globals fuel env offset
        program state = .ok (delta.map (stateMap (SystemInstrumentTrace.prepend state.quantum.2))) ∧
      (∀ next ∈ delta, After cut next) ∧ delta.map (stateMap Prod.fst) = outputs := by
  let fresh : State (α × List SystemInstrumentTrace.Event) :=
    SystemInstrumentTrace.attach [] (stateMap Prod.fst state)
  obtain ⟨delta, ran, projected⟩ := SystemInstrumentTrace.execution_success
    original gadgets globals fuel env offset program fresh outputs success
  have extended := SystemInstrumentTrace.execution_prepend original gadgets globals fuel env
    offset program state.quantum.2 fresh
  rw [ran] at extended
  have restored : stateMap (SystemInstrumentTrace.prepend state.quantum.2) fresh = state := by
    simp only [fresh, stateMap, SystemInstrumentTrace.attach, SystemInstrumentTrace.prepend,
      List.append_nil]
  rw [restored] at extended
  exact ⟨delta, extended.symm, checked_trace cut original gadgets globals fuel env offset
    program accepted fresh (by intro event member; cases member) delta ran, projected⟩

#verify_clean run_after
#verify_clean check_after
#verify_clean execute_after
#verify_clean dispatch_after
#verify_clean checked
#verify_clean leaf_preserves
#verify_clean checked_trace
#verify_clean checked_delta

end FormalRV.QParamSpecSys.SystemScheduleFloor
