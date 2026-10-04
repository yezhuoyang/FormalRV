import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds

/-! Record-production deadlines derived from the existing protocol interpreter. Intervening
operations and decoder updates cannot replace a produced record's readiness time. -/
namespace FormalRV.QParamSpecSys.ProtocolCausalBounds

set_option autoImplicit false

open FormalRV.System.SysProg Protocol

def ReadyStamp (state : State) (key : RecordKey) (finish : Nat) : Prop :=
  (∃ r ∈ state.records, r.key = key) ∧
    ∀ r ∈ state.records, r.key = key → r.readyAt = finish

theorem writes_fresh {timing : SysParams} {env : String → Nat} {s next : State}
    {op : SysOp} (legal : step timing env s op = some next)
    {key : RecordKey} (written : key ∈ recordKeys env op.writes) :
    ¬ ∃ r ∈ s.records, r.key = key := by
  have valid := step_valid legal
  simp only [validStep, Bool.and_eq_true] at valid
  have records := valid.1.2
  simp only [recordsOK, Bool.and_eq_true] at records
  simpa [List.any_eq_true] using List.all_eq_true.mp records.1.2 key written

theorem measurement_stamp {timing : SysParams} {env : String → Nat} {s next : State}
    {op : SysOp} {basis : Nat} (legal : step timing env s op = some next)
    (kind : op.kind = .measure basis) {key : RecordKey}
    (written : key ∈ recordKeys env op.writes) :
    ReadyStamp next key (op.startAt.toNs env + opHoldNsAt timing env op.kind) := by
  have fresh := writes_fresh legal written
  rw [step_eq_advance legal]
  simp only [ReadyStamp, advance, kind]
  constructor
  · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨key, written, rfl⟩), rfl⟩
  · intro r member same
    rcases List.mem_append.mp member with old | new
    · exact (fresh ⟨r, old, same⟩).elim
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp new
      rfl

theorem stamp_step {timing : SysParams} {env : String → Nat} {s next : State}
    {op : SysOp} {key : RecordKey} {finish : Nat}
    (stamp : ReadyStamp s key finish) (legal : step timing env s op = some next) :
    ReadyStamp next key finish := by
  obtain ⟨⟨old, member, same⟩, ready⟩ := stamp
  have absent : key ∉ recordKeys env op.writes :=
    fun written ↦ writes_fresh legal written ⟨old, member, same⟩
  rw [step_eq_advance legal]
  unfold ReadyStamp advance
  split
  all_goals
    first
    | constructor
      · refine ⟨_, List.mem_map.mpr ⟨old, member, rfl⟩, ?_⟩
        split <;> exact same
      · intro r hr equal
        obtain ⟨prior, hp, rfl⟩ := List.mem_map.mp hr
        split <;> rename_i h <;> simp only [h, ↓reduceIte] at equal <;>
          exact ready prior hp equal
    | constructor
      · exact ⟨old, List.mem_append_left _ member, same⟩
      · intro r hr equal
        rcases List.mem_append.mp hr with previous | new
        · exact ready r previous equal
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp new
          exact (absent (equal ▸ hk)).elim

theorem stamp_run {timing : SysParams} {env : String → Nat} {s next : State}
    {ops : List SysOp} {key : RecordKey} {finish : Nat}
    (stamp : ReadyStamp s key finish) (legal : run timing env ops s = some next) :
    ReadyStamp next key finish := by
  induction ops generalizing s with
  | nil => cases Option.some.inj legal; exact stamp
  | cons op ops ih =>
    cases first : step timing env s op with
    | none => simp [run, first] at legal
    | some middle =>
      exact ih (stamp_step stamp first) (by simpa [run, first] using legal)

theorem decode_deadline {timing : SysParams} {env : String → Nat} {s next : State}
    {op : SysOp} {rounds : FormalRV.QEC.Parametric.IdxExpr} {key : RecordKey} {finish : Nat}
    (stamp : ReadyStamp s key finish) (legal : step timing env s op = some next)
    (kind : op.kind = .decodeSyndrome rounds) (reads : key ∈ recordKeys env op.reads) :
    finish ≤ op.startAt.toNs env := by
  obtain ⟨r, member, same, ready⟩ := decode_has_ready_inputs legal kind reads
  rw [stamp.2 r member same] at ready
  exact ready

theorem causal_edge {timing : SysParams} {env : String → Nat} {s next : State}
    {a b : SysOp} {middle tail : List SysOp} {basis : Nat}
    {rounds : FormalRV.QEC.Parametric.IdxExpr} {key : RecordKey}
    (legal : run timing env (a :: middle ++ b :: tail) s = some next)
    (measured : a.kind = .measure basis) (decoded : b.kind = .decodeSyndrome rounds)
    (written : key ∈ recordKeys env a.writes) (reads : key ∈ recordKeys env b.reads) :
    a.startAt.toNs env + opHoldNsAt timing env a.kind ≤ b.startAt.toNs env := by
  change (step timing env s a).bind (run timing env (middle ++ b :: tail)) = some next at legal
  cases first : step timing env s a with
  | none => simp [first] at legal
  | some produced =>
    simp only [first, Option.bind_some, run_append] at legal
    cases mid : run timing env middle produced with
    | none => simp [mid] at legal
    | some prior =>
      have stamp := stamp_run (measurement_stamp first measured written) mid
      cases last : step timing env prior b with
      | none => simp [mid, run, last] at legal
      | some later => exact decode_deadline stamp last decoded reads

theorem causal_pair {timing : SysParams} {env : String → Nat} {s next : State}
    {a b : SysOp} {ops : List SysOp} {basis : Nat}
    {rounds : FormalRV.QEC.Parametric.IdxExpr} {key : RecordKey}
    (legal : run timing env ops s = some next) (pair : [a, b].Sublist ops)
    (measured : a.kind = .measure basis) (decoded : b.kind = .decodeSyndrome rounds)
    (written : key ∈ recordKeys env a.writes) (reads : key ∈ recordKeys env b.reads) :
    a.startAt.toNs env + opHoldNsAt timing env a.kind ≤ b.startAt.toNs env := by
  induction ops generalizing s with
  | nil => simp at pair
  | cons first rest ih =>
    rcases List.cons_sublist_cons'.mp pair with skipped | ⟨equal, tail⟩
    · cases hs : step timing env s first with
      | none => simp [run, hs] at legal
      | some after => exact ih (by simpa [run, hs] using legal) skipped
    · subst first
      obtain ⟨middle, suffix, rfl⟩ := List.mem_iff_append.mp (List.singleton_sublist.mp tail)
      exact causal_edge legal measured decoded written reads

open SourceScheduleBounds

/-- The dependency is derived from the actual source record stream, not from printed starts. -/
theorem source_deadline {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) {s next : State}
    (legal : run timing env schedule.ops s = some next) {a b : Fin raw.length}
    (pair : [a, b].Sublist (List.finRange raw.length)) {basis : Nat}
    {rounds : FormalRV.QEC.Parametric.IdxExpr} {key : RecordKey}
    (measured : (raw.get a).kind = .measure basis)
    (decoded : (raw.get b).kind = .decodeSyndrome rounds)
    (written : key ∈ recordKeys env (raw.get a).writes)
    (reads : key ∈ recordKeys env (raw.get b).reads) :
    schedule.starts a + opHoldNsAt timing env (raw.get a).kind ≤ schedule.starts b := by
  have keepA : ScheduledResources.recordStream env raw key a = true := by
    simp [ScheduledResources.recordStream, ScheduledResources.recordKeys, recordKeys,
      List.flatMap_append, recordKeys] at written ⊢
    exact Or.inr written
  have keepB : ScheduledResources.recordStream env raw key b = true := by
    simp [ScheduledResources.recordStream, ScheduledResources.recordKeys, recordKeys,
      List.flatMap_append, recordKeys] at reads ⊢
    exact Or.inl reads
  have filtered := pair.filter (ScheduledResources.recordStream env raw key)
  have kept : [a, b].Sublist
      ((List.finRange raw.length).filter (ScheduledResources.recordStream env raw key)) := by
    simpa only [List.filter_cons, keepA, keepB, List.filter_nil, Bool.true_eq, ↓reduceIte]
      using filtered
  rw [← schedule.recordOrder key] at kept
  have ordered := (kept.trans List.filter_sublist).map schedule.operation
  have deadline := causal_pair legal ordered
    (by simpa [Retiming.operation, retime] using measured)
    (by simpa [Retiming.operation, retime] using decoded)
    (by simpa [Retiming.operation, retime] using written)
    (by simpa [Retiming.operation, retime] using reads)
  simpa [Retiming.operation, retime, Time.toNs] using deadline

theorem source_lower {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) {s next : State}
    (legal : run timing env schedule.ops s = some next) {a b : Fin raw.length}
    (pair : [a, b].Sublist (List.finRange raw.length)) {basis : Nat}
    {rounds : FormalRV.QEC.Parametric.IdxExpr} {key : RecordKey}
    (measured : (raw.get a).kind = .measure basis)
    (decoded : (raw.get b).kind = .decodeSyndrome rounds)
    (written : key ∈ recordKeys env (raw.get a).writes)
    (reads : key ∈ recordKeys env (raw.get b).reads) :
    opHoldNsAt timing env (raw.get a).kind + opHoldNsAt timing env (raw.get b).kind ≤
      TextResourceAudit.completionNs timing env schedule.ops := by
  have edge := source_deadline schedule legal pair measured decoded written reads
  have member : schedule.operation b ∈ schedule.ops := List.mem_map.mpr
    ⟨b, schedule.complete.mem_iff.mpr (List.mem_finRange b), rfl⟩
  have finish := completion_member timing env member
  simp only [Retiming.operation, retime, Time.toNs, nexpr_eval]
    at finish
  omega

#verify_clean writes_fresh
#verify_clean measurement_stamp
#verify_clean stamp_step
#verify_clean stamp_run
#verify_clean decode_deadline
#verify_clean causal_edge
#verify_clean causal_pair
#verify_clean source_deadline
#verify_clean source_lower

end FormalRV.QParamSpecSys.ProtocolCausalBounds
