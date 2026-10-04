import FormalRV.QParamSpecSys.Execution.MixedProtocolExecution

/-! Infer local protocol inputs from actual preceding outputs. Each chunk is certified only on
its touched records and routes; all other tokens are framed. The existing mixed-plan theorem
constructs the global run. Chunk boundaries never create ready records or discard pending ones.
This is a finite certificate producer, not a QEC semantics or service-capacity theorem.
-/
namespace FormalRV.QParamSpecSys.ProtocolInterfaces
open FormalRV.System.SysProg Protocol ProtocolFraming MixedProtocolExecution
set_option autoImplicit false

def idle (timing : SysParams) (env : String → Nat) (state : State) : Cursor timing env :=
  ⟨state, [], state, rfl⟩

def recordNeeded (env : String → Nat) (ops : List SysOp) (record : Record) : Bool :=
  ops.any fun op ↦ (traffic env op).contains record.key

def routeNeeded (env : String → Nat) (ops : List SysOp) (route : Route) : Bool :=
  ops.any fun op ↦ route.keys.any
    (invalidates env op ++ Lifetimes.keysOf env 1 op.qubits).contains

def localInput (env : String → Nat) (ops : List SysOp) (state : State) : State :=
  ⟨state.records.filter (recordNeeded env ops), state.routes.filter (routeNeeded env ops),
    state.lastStart⟩

def foreignInput (env : String → Nat) (ops : List SysOp) (state : State) : State :=
  ⟨state.records.filter (fun r ↦ !recordNeeded env ops r),
    state.routes.filter (fun r ↦ !routeNeeded env ops r), state.lastStart⟩

theorem input_partition (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) (state : State) :
    Transfer [idle timing env state]
      [idle timing env (foreignInput env ops state), idle timing env (localInput env ops state)] := by
  constructor
  · simpa [aggregate, idle, foreignInput, localInput] using
      ((List.filter_append_perm (recordNeeded env ops) state.records).symm.trans
        List.perm_append_comm)
  · simpa [aggregate, idle, foreignInput, localInput] using
      ((List.filter_append_perm (routeNeeded env ops) state.routes).symm.trans
        List.perm_append_comm)

theorem foreign_separate (env : String → Nat) (ops : List SysOp) (state : State)
    (op : SysOp) (member : op ∈ ops) : Separate env (foreignInput env ops state) op := by
  constructor
  · intro record present touched
    have omitted := (List.mem_filter.mp present).2
    have needed : recordNeeded env ops record = true := by
      exact List.any_eq_true.mpr ⟨op, member, by simpa using touched⟩
    simp [needed] at omitted
  · intro route present key inRoute touched
    have omitted := (List.mem_filter.mp present).2
    have needed : routeNeeded env ops route = true := by
      apply List.any_eq_true.mpr
      refine ⟨op, member, List.any_eq_true.mpr ⟨key, inRoute, ?_⟩⟩
      simpa using List.mem_append_left (Lifetimes.keysOf env 1 op.qubits) touched
    simp [needed] at omitted

theorem plan_append {timing : SysParams} {env : String → Nat}
    {before middle after : List (Cursor timing env)} {a b c : Nat} {left right : List SysOp}
    (first : Plan timing env before a left middle b)
    (second : Plan timing env middle b right after c) :
    Plan timing env before a (left ++ right) after c := by
  induction first with
  | nil => exact second
  | boundary transfer tail ih => exact .boundary transfer (ih second)
  | internal cursor op todo next separate later tail ih =>
    exact .internal cursor op todo next separate later (ih second)

/-- One reusable local proof supplies all internal steps. The foreign state is never executed. -/
theorem local_plan {timing : SysParams} {env : String → Nat}
    (foreign : State) (cursor : Cursor timing env)
    (separate : ∀ op ∈ cursor.pending, Separate env foreign op) :
    Plan timing env [idle timing env foreign, cursor] cursor.state.lastStart cursor.pending
      [idle timing env foreign, idle timing env cursor.target] cursor.target.lastStart := by
  generalize pendingEq : cursor.pending = ops
  induction ops generalizing cursor with
  | nil =>
    have stateEq : cursor.state = cursor.target := by
      have h := cursor.certified
      rw [pendingEq, run] at h
      exact Option.some.inj h
    have cursorEq : cursor = idle timing env cursor.target := by
      cases cursor
      simp_all [idle]
    rw [cursorEq]
    exact .nil
  | cons op ops ih =>
    have accepted := (cursor.next pendingEq).1
    have valid := step_valid accepted
    simp only [validStep, Bool.and_eq_true] at valid
    apply Plan.internal (front := [idle timing env foreign]) (rest := []) cursor op ops pendingEq
      (by simpa [aggregate, idle] using separate op (by simp [pendingEq]))
      (by simpa using valid.2)
    exact ih (cursor.advance op ops pendingEq)
      (fun child h ↦ separate child (by rw [pendingEq]; exact List.mem_cons_of_mem _ h)) rfl

structure Region (timing : SysParams) (env : String → Nat) (ops : List SysOp) (before : State) where
  after : State
  plan : Plan timing env [idle timing env before] before.lastStart ops
    [idle timing env after] after.lastStart

/-- A previously proved gadget-local cursor may be supplied here without re-running its body. -/
def fromLocal {timing : SysParams} {env : String → Nat} {ops : List SysOp} {before : State}
    (cursor : Cursor timing env) (input : cursor.state = localInput env ops before)
    (body : cursor.pending = ops) : Region timing env ops before := by
  let foreign := foreignInput env ops before
  let after := framed foreign cursor.target
  refine ⟨after, .boundary (middle := [idle timing env foreign, cursor]) ?_ ?_⟩
  · have split := input_partition timing env ops before
    exact ⟨by simpa [aggregate, idle, input, foreign] using split.records,
      by simpa [aggregate, idle, input, foreign] using split.routes⟩
  · have localProof := local_plan foreign cursor
      (fun op h ↦ foreign_separate env ops before op (body ▸ h))
    have returned : Transfer [idle timing env foreign, idle timing env cursor.target]
        [idle timing env after] := ⟨by simp [aggregate, idle, after, framed],
          by simp [aggregate, idle, after, framed]⟩
    have result := plan_append localProof (Plan.boundary returned Plan.nil)
    simpa [body, input, localInput, after, framed] using result

def certifyRegion (timing : SysParams) (env : String → Nat) (ops : List SysOp) (before : State) :
    Option (Region timing env ops before) :=
  match accepted : run timing env ops (localInput env ops before) with
  | none => none
  | some target => some (fromLocal ⟨_, ops, target, accepted⟩ rfl rfl)

/-- Sequential chunks may be caller fragments, complete gadgets, or loop invocations. The exact
flattened operation list indexes the proof, so a chunk cannot silently omit an instruction. -/
def assembleWith (timing : SysParams) (env : String → Nat)
    (certify : (ops : List SysOp) → (before : State) → Option (Region timing env ops before)) :
    (chunks : List (List SysOp)) →
    (before : State) → Option (Region timing env chunks.flatten before)
  | [], before => some ⟨before, .nil⟩
  | chunk :: chunks, before => do
    let first ← certify chunk before
    let rest ← assembleWith timing env certify chunks first.after
    return ⟨rest.after, plan_append first.plan rest.plan⟩

/-- The default producer checks local regions. Large developments can instead supply reusable
parametric gadget proofs through `assembleWith` and `fromLocal`; its result type enforces the
same exact input state and operation list, regardless of how that local proof was obtained. -/
def assemble (timing : SysParams) (env : String → Nat) (chunks : List (List SysOp))
    (before : State) : Option (Region timing env chunks.flatten before) :=
  assembleWith timing env (certifyRegion timing env) chunks before

theorem Region.execute {timing : SysParams} {env : String → Nat} {ops : List SysOp} {before : State}
    (region : Region timing env ops before) :
    ∃ output, run timing env ops before = some output ∧
      output.records.Perm region.after.records ∧ output.routes.Perm region.after.routes ∧
      output.lastStart = region.after.lastStart := by
  simpa [aggregate, idle] using region.plan.execute
    (global := before) (by simp [aggregate, idle]) (by simp [aggregate, idle]) rfl

#verify_clean input_partition
#verify_clean foreign_separate
#verify_clean plan_append
#verify_clean local_plan
#verify_clean fromLocal
#verify_clean assembleWith
#verify_clean assemble
#verify_clean Region.execute
end FormalRV.QParamSpecSys.ProtocolInterfaces
