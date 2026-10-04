import FormalRV.QParamSpecSys.Instrument.SystemInstrumentConservation

/-! Payload transport for the existing branch-sensitive executor. Records, branch order and
errors are preserved exactly. The structural proof is shared by quantum coordinate changes
and other local refinements; it does not admit resource costs or erase failed operations. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentTransport

open FormalRV.QParamPPM.Instrument SystemInstrument FormalRV.System.SysProg

variable {α β : Type*}

def stateMap (f : α → β) (state : State α) : State β :=
  ⟨f state.quantum, state.records⟩

def resultMap (f : α → β) : Result α → Result β
  | .error reason => .error reason
  | .ok states => .ok (states.map (stateMap f))

def Transports (f : α → β) (left : Step α) (right : Step β) : Prop :=
  ∀ state, resultMap f (left state) = right (stateMap f state)

theorem success (f : α → β) (left : Step α) (right : Step β)
    (transport : Transports f left right) (state : State α) (outputs : List (State α))
    (executed : left state = .ok outputs) :
    right (stateMap f state) = .ok (outputs.map (stateMap f)) := by
  rw [← transport, executed]
  rfl

/-- An unobserved physical channel updates the quantum payload without creating a record. -/
def channel (action : α → α) : Step α := fun state ↦
  .ok [{ state with quantum := action state.quantum }]

theorem channel_map (f : α → β) (left : α → α) (right : β → β)
    (commutes : ∀ q, f (left q) = right (f q)) :
    Transports f (channel left) (channel right) := by
  intro state
  simp only [channel, resultMap, List.map_cons, List.map_nil, stateMap, commutes]

theorem pure (f : α → β) : Transports f pureStep pureStep := by
  intro state
  rfl

theorem error (f : α → β) (reason : Error) :
    Transports f (fun _ ↦ .error reason) (fun _ ↦ .error reason) := by
  intro state
  rfl

theorem collect_map (f : α → β) (left : Step α) (right : Step β)
    (localProof : Transports f left right) (states : List (State α)) :
    resultMap f (collect left states) = collect right (states.map (stateMap f)) := by
  induction states with
  | nil => rfl
  | cons state states ih =>
    have head := localProof state
    cases first : left state with
    | error reason => simp [collect, first, ← head, resultMap]
    | ok outputs =>
      cases rest : collect left states with
      | error reason => simp [collect, first, ← head, ← ih, rest, resultMap]
      | ok tail => simp [collect, first, ← head, ← ih, rest, resultMap]

theorem follow_map (f : α → β) (left : Step α) (right : Step β)
    (localProof : Transports f left right) (states : Result α) :
    resultMap f (follow states left) = follow (resultMap f states) right := by
  cases states with
  | error reason => rfl
  | ok states => exact collect_map f left right localProof states

theorem sequence (f : α → β) (a b : Step α) (c d : Step β)
    (first : Transports f a c) (second : Transports f b d) :
    Transports f (fun state ↦ follow (a state) b) (fun state ↦ follow (c state) d) := by
  intro state
  rw [follow_map f b d second, first]

theorem indices (f : α → β) (left : Nat → Step α) (right : Nat → Step β)
    (is : List Nat) (localProof : ∀ i ∈ is, Transports f (left i) (right i)) :
    Transports f (runIndices left is) (runIndices right is) := by
  induction is with
  | nil => exact pure f
  | cons i is ih =>
    exact sequence f _ _ _ _ (localProof i (by simp))
      (ih (fun j h ↦ localProof j (by simp [h])))

/-- Only reached syntax occurrences require contracts; opaque callees remain local obligations. -/
def Requirements (f : α → β) (left : Leaf α) (right : Leaf β)
    (ca : Calls α) (cb : Calls β) (env : Environment) (offset : Nat) : SysProg → Prop
  | .skip => True
  | .op op => Transports f (left env offset op) (right env offset op)
  | .seq a b => Requirements f left right ca cb env offset a ∧
      Requirements f left right ca cb env offset b
  | .guard _ body => Requirements f left right ca cb env offset body
  | .forRange name lo hi period body =>
      ∀ j ∈ List.range (hi.eval env - lo.eval env),
        Requirements f left right ca cb (bind env name (lo.eval env + j))
          (offset + j * period.toNs env) body
  | .call name args startAt => Transports f
      (ca name (args.map (fun arg ↦ arg.eval env)) (offset + startAt.toNs env))
      (cb name (args.map (fun arg ↦ arg.eval env)) (offset + startAt.toNs env))

theorem run_scoped (f : α → β) (left : Leaf α) (right : Leaf β)
    (ca : Calls α) (cb : Calls β) (env : Environment) (offset : Nat) (program : SysProg)
    (contracts : Requirements f left right ca cb env offset program) :
    Transports f (run left ca env offset program) (run right cb env offset program) := by
  induction program generalizing env offset with
  | skip => exact pure f
  | op op => exact contracts
  | seq a b iha ihb =>
    exact sequence f _ _ _ _ (iha env offset contracts.1) (ihb env offset contracts.2)
  | guard bands body ih =>
    intro state
    change resultMap f (if selected env bands state.records then _ else _) =
      if selected env bands state.records then _ else _
    split
    · exact ih env offset contracts state
    · rfl
  | forRange name lo hi period body ih =>
    exact indices f _ _ _ (fun j member ↦ ih _ _ (contracts j member))
  | call name args startAt => exact contracts

theorem run_all (f : α → β) (left : Leaf α) (right : Leaf β)
    (ca : Calls α) (cb : Calls β)
    (leaves : ∀ env offset op, Transports f (left env offset op) (right env offset op))
    (calls : ∀ name args offset, Transports f (ca name args offset) (cb name args offset))
    (env : Environment) (offset : Nat) (program : SysProg) :
    Transports f (run left ca env offset program) (run right cb env offset program) := by
  apply run_scoped
  induction program generalizing env offset with
  | skip => trivial
  | op op => exact leaves env offset op
  | seq a b iha ihb => exact ⟨iha env offset, ihb env offset⟩
  | guard bands body ih => exact ih env offset
  | forRange name lo hi period body ih => exact fun j _ ↦ ih _ _
  | call name args startAt => exact calls name _ _

/-- Actual lexical call dispatch, including failed lookup, wrong arity and exhausted fuel. -/
theorem execute_all (f : α → β) (left : Leaf α) (right : Leaf β)
    (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (leaves : ∀ env offset op, Transports f (left env offset op) (right env offset op))
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg) :
    Transports f (execute left gadgets globals fuel env offset program)
      (execute right gadgets globals fuel env offset program) := by
  induction fuel generalizing env offset program with
  | zero => exact run_all f left right _ _ leaves (fun name _ _ ↦ error f _) _ _ _
  | succ fuel ih =>
    apply run_all f left right _ _ leaves
    intro name args start state
    split
    · rfl
    · split
      · exact ih _ _ _ state
      · rfl

/-- The scoped caller rule also uses the actual dispatcher, rather than invented call outputs. -/
theorem execute_scoped (f : α → β) (left : Leaf α) (right : Leaf β)
    (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg)
    (contracts : Requirements f left right
      (SystemInstrumentConservation.dispatch left gadgets globals fuel)
      (SystemInstrumentConservation.dispatch right gadgets globals fuel) env offset program) :
    Transports f (execute left gadgets globals fuel env offset program)
      (execute right gadgets globals fuel env offset program) := by
  rw [SystemInstrumentConservation.execute_eq_run_dispatch,
    SystemInstrumentConservation.execute_eq_run_dispatch]
  exact run_scoped f left right _ _ env offset program contracts

#verify_clean success
#verify_clean channel_map
#verify_clean pure
#verify_clean error
#verify_clean collect_map
#verify_clean follow_map
#verify_clean sequence
#verify_clean indices
#verify_clean run_scoped
#verify_clean run_all
#verify_clean execute_all
#verify_clean execute_scoped

end FormalRV.QParamSpecSys.SystemInstrumentTransport
