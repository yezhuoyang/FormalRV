import FormalRV.QParamSpecSys.SSA.ProtocolSSA
import FormalRV.QParamSpecSys.Execution.ProtocolHistory
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Record postconditions extracted from canonical executions. Calls retain their caller's
records and append records they have already decoded; final decoders can then close a selected
pending band without reading unrelated history. No additional protocol interpreter is used. -/
namespace FormalRV.QParamSpecSys.ProtocolRecordBoundary
open FormalRV.System.SysProg FormalRV.QEC.Parametric Protocol
set_option autoImplicit false

def Closed (record : Record) : Prop :=
  record.key.1 ≠ .syndrome ∨ record.decodedAt.isSome = true

def Extension (before after : State) : Prop :=
  ∃ added, after.records = before.records ++ added ∧ ∀ record ∈ added, Closed record

theorem complete_iff (state : State) :
    complete state = true ↔ ∀ record ∈ state.records, Closed record := by
  simp [complete, Closed, List.all_eq_true, Bool.or_eq_true]

theorem Extension.trans {a b c : State} (first : Extension a b) (second : Extension b c) :
    Extension a c := by
  obtain ⟨left, leftRecords, leftClosed⟩ := first
  obtain ⟨right, rightRecords, rightClosed⟩ := second
  refine ⟨left ++ right, by rw [rightRecords, leftRecords, List.append_assoc], ?_⟩
  intro record member
  exact (List.mem_append.mp member).elim (leftClosed record) (rightClosed record)

theorem Extension.cover {before after : State} {keys : List RecordKey}
    (extension : Extension before after)
    (covered : ∀ record ∈ before.records, Closed record ∨ record.key ∈ keys) :
    ∀ record ∈ after.records, Closed record ∨ record.key ∈ keys := by
  obtain ⟨added, records, closed⟩ := extension
  rw [records]
  intro record member
  exact (List.mem_append.mp member).elim (covered record) (fun h ↦ Or.inl (closed record h))

theorem advance_deadline (timing : SysParams) (env : String → Nat) (state : State)
    (op : SysOp) (finish : Nat)
    (before : ∀ record ∈ state.records, record.readyAt ≤ finish)
    (time : op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish) :
    (∀ record ∈ (advance timing env state op).records, record.readyAt ≤ finish) ∧
      (advance timing env state op).lastStart ≤ finish := by
  refine ⟨?_, (Nat.le_add_right _ _).trans time⟩
  cases kind : op.kind <;> simp only [advance, kind]
  all_goals first
    | intro record member
      rcases List.mem_append.mp member with old | new
      · exact before record old
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp new
        simpa only [kind] using time
    | intro record member
      obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
      split <;> exact before old present

/-- Readiness follows from the proved schedule bound, even when the execution is opaque. -/
theorem deadline {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : State} {finish : Nat} (ran : run timing env ops before = some after)
    (ready : ∀ record ∈ before.records, record.readyAt ≤ finish)
    (clock : before.lastStart ≤ finish)
    (bounded : TextResourceAudit.completionNs timing env ops ≤ finish) :
    (∀ record ∈ after.records, record.readyAt ≤ finish) ∧ after.lastStart ≤ finish := by
  have all : ∀ op ∈ ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish := by
    intro op member
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp bounded _
      (List.mem_map.mpr ⟨op, member, rfl⟩)
  clear bounded
  induction ops generalizing before with
  | nil => cases Option.some.inj ran; exact ⟨ready, clock⟩
  | cons op rest ih =>
    obtain ⟨middle, stepped, tail⟩ := Option.bind_eq_some_iff.mp ran
    have current := advance_deadline timing env before op finish ready (all op (by simp))
    rw [← step_eq_advance stepped] at current
    exact ih tail current.1 current.2 (fun item member ↦ all item (by simp [member]))

/-- A locally closed call appends only closed records, preserving each old record exactly. -/
theorem closed_call {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {localAfter before after : State} {epoch : Nat}
    (localRun : run timing env ops ⟨[], [], epoch⟩ = some localAfter)
    (localClosed : complete localAfter = true)
    (separate : ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env before op)
    (nonempty : ops ≠ []) (clock : before.lastStart ≤ epoch)
    (actual : run timing env ops before = some after) : Extension before after := by
  have framed := ProtocolHistory.run_empty_entry localRun separate nonempty clock
  have same := Option.some.inj (actual.symm.trans framed)
  refine ⟨localAfter.records, congrArg State.records same, (complete_iff _).mp localClosed⟩

def Decoder (env : String → Nat) (op : SysOp) : Prop := match op.kind with
  | .decodeSyndrome rounds => 0 < rounds.eval env
  | .decodeSyndromeInput rounds input => 0 < rounds.eval env ∧ 0 < input.eval env
  | _ => False

/-- Decode a subset of retained history, with no syntactic bound on the input width. -/
theorem decode_step (timing : SysParams) (env : String → Nat) (state : State) (op : SysOp)
    (decoder : Decoder env op) (bands : bandsValid env op.reads = true)
    (nonempty : recordKeys env op.reads ≠ []) (writes : op.writes = [])
    (available : recordKeys env op.reads ⊆ state.records.map Record.key)
    (ready : ∀ record ∈ state.records, record.readyAt ≤ op.startAt.toNs env)
    (clock : state.lastStart ≤ op.startAt.toNs env) :
    step timing env state op = some (advance timing env state op) := by
  have raw : (recordKeys env op.reads).all (rawReady state (op.startAt.toNs env)) = true := by
    apply List.all_eq_true.mpr
    intro key member
    obtain ⟨record, present, same⟩ := List.mem_map.mp (available member)
    exact List.any_eq_true.mpr ⟨record, present, by simp [same, ready record present]⟩
  have notEmpty : (recordKeys env op.reads).isEmpty = false := by
    cases h : recordKeys env op.reads with
    | nil => exact False.elim (nonempty h)
    | cons key rest => rfl
  have valid : validStep env state op = true := by
    have emptyBands : bandsValid env [] = true := rfl
    have emptyKeys : recordKeys env [] = [] := rfl
    cases kind : op.kind <;> simp only [Decoder, kind] at decoder <;> try contradiction
    all_goals
      simp [validStep, routeOK, recordsOK, kind, bands, writes, emptyKeys,
        emptyBands, decoder, notEmpty, raw, clock]
  simp only [step, valid, ↓reduceIte]

theorem decode_keys (timing : SysParams) (env : String → Nat) (state : State) (op : SysOp)
    (decoder : Decoder env op) :
    (advance timing env state op).records.map Record.key = state.records.map Record.key := by
  cases kind : op.kind <;> simp only [Decoder, kind] at decoder <;> try contradiction
  all_goals
    simp only [advance, kind, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro record _
    split <;> rfl

theorem decode_complete (timing : SysParams) (env : String → Nat) (state : State) (op : SysOp)
    (decoder : Decoder env op)
    (covered : ∀ record ∈ state.records, Closed record ∨ record.key ∈ recordKeys env op.reads) :
    complete (advance timing env state op) = true := by
  apply (complete_iff _).mpr
  cases kind : op.kind <;> simp only [Decoder, kind] at decoder <;> try contradiction
  all_goals
    intro record member
    simp only [advance, kind] at member
    obtain ⟨prior, present, rfl⟩ := List.mem_map.mp member
    change Closed (if _ then _ else _)
    split
    · exact Or.inr rfl
    · rename_i absent
      rcases covered prior present with closed | read
      · exact closed
      · exact False.elim (absent (List.contains_iff_mem.mpr read))

#verify_clean complete_iff
#verify_clean Extension.trans
#verify_clean Extension.cover
#verify_clean advance_deadline
#verify_clean deadline
#verify_clean closed_call
#verify_clean decode_step
#verify_clean decode_keys
#verify_clean decode_complete
end FormalRV.QParamSpecSys.ProtocolRecordBoundary
