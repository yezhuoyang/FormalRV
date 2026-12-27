import FormalRV.QParamSpecSys.Execution.ProtocolFraming

/-!
# Interleaving protocol proofs with separate footprints

This module composes protocol proofs in chronological interleavings with separate quantum and record
footprints. `Within` and `Covers` state the partition, `valid_of_partition`, `advance_partition`,
`step_in_partition` and `advance_within` are the step lemmas, and `run_weave` is the composition result.
-/
namespace FormalRV.QParamSpecSys.ProtocolInterleaving
open FormalRV.System.SysProg Protocol ProtocolFraming LifetimeInterleaving
set_option autoImplicit false
set_option maxHeartbeats 1600000

def Within (quantum : List Lifetimes.Key) (classical : List RecordKey) (state : State) : Prop :=
  (∀ record ∈ state.records, record.key ∈ classical) ∧
  (∀ route ∈ state.routes, ∀ key ∈ route.keys, key ∈ quantum)

def Covers (env : String → Nat) (quantum : List Lifetimes.Key)
    (classical : List RecordKey) (ops : List SysOp) : Prop :=
  ∀ op ∈ ops, (traffic env op ⊆ classical) ∧
    (invalidates env op ⊆ quantum) ∧ (Lifetimes.keysOf env 1 op.qubits ⊆ quantum)

theorem valid_of_partition {env : String → Nat} {localState global : State} {op : SysOp}
    (records : global.records.Perm localState.records)
    (routes : global.routes.Perm localState.routes)
    (valid : validStep env localState op = true)
    (clock : global.lastStart ≤ op.startAt.toNs env) : validStep env global op = true := by
  simp only [validStep, Bool.and_eq_true] at valid ⊢
  refine ⟨?_, by simpa using! clock⟩
  have raw (t : Nat) : rawReady global t = rawReady localState t :=
    funext (fun _ ↦ records.any_eq)
  have control (t : Nat) : controlReady global t = controlReady localState t :=
    funext (fun _ ↦ records.any_eq)
  have frame (t : Nat) : frameReady global t = frameReady localState t :=
    funext (fun _ ↦ records.any_eq)
  have route (t : Nat) : routeReady global t = routeReady localState t :=
    funext (fun _ ↦ routes.any_eq)
  simpa only [routeOK, recordsOK, raw, control, frame, route, records.any_eq] using! valid.1

theorem advance_partition (timing : SysParams) (env : String → Nat) (op : SysOp)
    {left right : State} (records : left.records.Perm right.records)
    (routes : left.routes.Perm right.routes) :
    (advance timing env left op).records.Perm (advance timing env right op).records ∧
      (advance timing env left op).routes.Perm (advance timing env right op).routes := by
  constructor
  · cases kind : op.kind <;> simp only [advance, kind]
    all_goals first | exact records.map _ | exact records.append_right _
  · cases kind : op.kind <;> simp only [advance, kind]
    all_goals first | exact routes.filter _ | exact (routes.filter _).append_right _

/-- Place a locally certified transition into an arbitrary ordering of the global frame. -/
theorem step_in_partition {timing : SysParams} {env : String → Nat}
    {before after foreign global : State} {op : SysOp}
    (accepted : step timing env before op = some after)
    (separate : Separate env foreign op)
    (records : global.records.Perm (foreign.records ++ before.records))
    (routes : global.routes.Perm (foreign.routes ++ before.routes))
    (clock : global.lastStart ≤ op.startAt.toNs env) :
    step timing env global op = some (advance timing env global op) ∧
      (advance timing env global op).records.Perm (foreign.records ++ after.records) ∧
      (advance timing env global op).routes.Perm (foreign.routes ++ after.routes) := by
  have valid := valid_of_partition records routes
    (valid_framed separate (step_valid accepted)) clock
  have same := advance_partition timing env op (right := framed foreign before) records routes
  rw [advance_framed timing env foreign before op separate, ← step_eq_advance accepted] at same
  exact ⟨by simp only [step, valid, ↓reduceIte], same⟩

theorem advance_within {timing : SysParams} {env : String → Nat}
    {before : State} {op : SysOp} {quantum : List Lifetimes.Key} {classical : List RecordKey}
    (incoming : Within quantum classical before)
    (covered : traffic env op ⊆ classical)
    (qubits : Lifetimes.keysOf env 1 op.qubits ⊆ quantum) :
    Within quantum classical (advance timing env before op) := by
  constructor
  · intro record member
    cases kind : op.kind <;> simp only [advance, kind] at member
    all_goals try
      rcases List.mem_append.mp member with old | fresh
      · exact incoming.1 record old
      · obtain ⟨key, present, rfl⟩ := List.mem_map.mp fresh
        exact covered (List.mem_append_right _ present)
    all_goals
      obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
      split <;> exact incoming.1 old present
  · intro route member key present
    cases kind : op.kind <;> simp only [advance, kind] at member
    all_goals try exact incoming.2 route (List.mem_filter.mp member).1 key present
    rcases List.mem_append.mp member with old | fresh
    · exact incoming.2 route (List.mem_filter.mp old).1 key present
    · have equal := List.mem_singleton.mp fresh
      subst route
      exact qubits present

/-- Local protocol proofs suffice for any chronological weave of disjoint complete footprints. -/
theorem run_weave {timing : SysParams} {env : String → Nat}
    {leftQ rightQ : List Lifetimes.Key} {leftC rightC : List RecordKey}
    (quantumSeparate : List.Disjoint leftQ rightQ)
    (classicalSeparate : List.Disjoint leftC rightC)
    {a b out : List SysOp} (weave : Weave a b out)
    {left right global leftEnd rightEnd : State}
    (leftRun : run timing env a left = some leftEnd)
    (rightRun : run timing env b right = some rightEnd)
    (leftCover : Covers env leftQ leftC a) (rightCover : Covers env rightQ rightC b)
    (leftWithin : Within leftQ leftC left) (rightWithin : Within rightQ rightC right)
    (records : global.records.Perm (left.records ++ right.records))
    (routes : global.routes.Perm (left.routes ++ right.routes))
    (ordered : chronological env out global.lastStart) :
    ∃ result, run timing env out global = some result ∧
      result.records.Perm (leftEnd.records ++ rightEnd.records) ∧
      result.routes.Perm (leftEnd.routes ++ rightEnd.routes) := by
  induction weave generalizing left right global with
  | nil =>
      cases Option.some.inj leftRun
      cases Option.some.inj rightRun
      exact ⟨global, rfl, records, routes⟩
  | @left a b out op weave ih =>
      obtain ⟨next, stepped, remaining⟩ := Option.bind_eq_some_iff.mp leftRun
      have separate : Separate env right op := by
        constructor
        · intro record member touched
          exact List.disjoint_left.mp classicalSeparate
            ((leftCover op (by simp)).1 touched) (rightWithin.1 record member)
        · intro route member key present touched
          exact List.disjoint_left.mp quantumSeparate
            ((leftCover op (by simp)).2.1 touched) (rightWithin.2 route member key present)
      have placed := step_in_partition stepped separate
        (records.trans List.perm_append_comm) (routes.trans List.perm_append_comm) ordered.1
      have nextWithin : Within leftQ leftC next := by
        rw [step_eq_advance stepped]
        exact advance_within leftWithin (leftCover op (by simp)).1 (leftCover op (by simp)).2.2
      obtain ⟨result, ran, finalRecords, finalRoutes⟩ := ih remaining rightRun
        (fun child member ↦ leftCover child (by simp [member])) rightCover nextWithin rightWithin
        (placed.2.1.trans List.perm_append_comm) (placed.2.2.trans List.perm_append_comm) ordered.2
      exact ⟨result, by simp only [run, placed.1, Option.bind_some]; exact ran,
        finalRecords, finalRoutes⟩
  | @right a b out op weave ih =>
      obtain ⟨next, stepped, remaining⟩ := Option.bind_eq_some_iff.mp rightRun
      have separate : Separate env left op := by
        constructor
        · intro record member touched
          exact List.disjoint_left.mp classicalSeparate (leftWithin.1 record member)
            ((rightCover op (by simp)).1 touched)
        · intro route member key present touched
          exact List.disjoint_left.mp quantumSeparate (leftWithin.2 route member key present)
            ((rightCover op (by simp)).2.1 touched)
      have placed := step_in_partition stepped separate records routes ordered.1
      have nextWithin : Within rightQ rightC next := by
        rw [step_eq_advance stepped]
        exact advance_within rightWithin (rightCover op (by simp)).1 (rightCover op (by simp)).2.2
      obtain ⟨result, ran, finalRecords, finalRoutes⟩ := ih leftRun remaining leftCover
        (fun child member ↦ rightCover child (by simp [member])) leftWithin nextWithin
        placed.2.1 placed.2.2 ordered.2
      exact ⟨result, by simp only [run, placed.1, Option.bind_some]; exact ran,
        finalRecords, finalRoutes⟩

#verify_clean valid_of_partition
#verify_clean advance_partition
#verify_clean step_in_partition
#verify_clean advance_within
#verify_clean run_weave
end FormalRV.QParamSpecSys.ProtocolInterleaving
