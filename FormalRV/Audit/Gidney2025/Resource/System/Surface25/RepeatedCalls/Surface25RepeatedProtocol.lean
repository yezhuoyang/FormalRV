import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25ProtocolHistory

/-! Repeated extraction/decoder calls reuse one saved protocol proof. The induction carries
all old records and routes and establishes fresh SSA record intervals for every invocation.
This is protocol admission, not yet a whole-caller physical/source resource certificate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedProtocol
open FormalRV.System.SysProg FormalRV.QParamSpecSys Protocol
open Surface25Completion Surface25RegisterFamily Surface25ProtocolHistory
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def quantum (i : Nat) : Reg → Nat
  | .anc => 624 * i
  | _ => 0

def classical (i : Nat) : CReg → Nat
  | .syndrome => 624 * i
  | _ => 0

def body (i : Nat) := scheduledOps (quantum i) (classical i) (212175 * i)

def history : Nat → State
  | 0 => Protocol.initial []
  | i + 1 => output (quantum i) (classical i) (212175 * i) (history i)

def operations (n : Nat) := (List.range n).flatMap body

theorem original_record_bounds (record : Record)
    (member : record ∈ Surface25Protocol.execution.final.records) :
    record.key.1 = .syndrome ∧ record.key.2 < 624 := by
  change record ∈ Surface25Protocol.before.records.map (fun source ↦
    { source with decodedAt := some (Surface25Protocol.decoder.startAt.toNs program.env +
      opHoldNsAt timing program.env Surface25Protocol.decoder.kind) }) at member
  obtain ⟨source, present, equal⟩ := List.mem_map.mp member
  subst record
  have bound := List.all_eq_true.mp Surface25ProtocolPrefix.record_bounds source present
  simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using bound

theorem local_record_bounds (i : Nat) (record : Record)
    (member : record ∈ (scheduledExecution (quantum i) (classical i)
      (212175 * i)).protocolAfter.records) :
    record.key.1 = .syndrome ∧ record.key.2 < 624 * (i + 1) := by
  change record ∈ (Surface25Protocol.execution.final.records.map
    (IdentityTransport.record (RegisterOffset.frameRenaming (quantum i) (classical i)))).map
      (ClockTranslation.record (212175 * i)) at member
  obtain ⟨moved, present, equal⟩ := List.mem_map.mp member
  subst record
  obtain ⟨source, inside, equal⟩ := List.mem_map.mp present
  subst moved
  have bound := original_record_bounds source inside
  change source.key.1 = .syndrome ∧
    source.key.2 + classical i source.key.1 < 624 * (i + 1)
  rw [bound.1]
  exact ⟨rfl, by simp only [classical]; omega⟩

theorem record_bounds (n : Nat) : ∀ record ∈ (history n).records,
    record.key.1 = .syndrome ∧ record.key.2 < 624 * n := by
  induction n with
  | zero => simp [history, Protocol.initial]
  | succ n ih =>
    intro record member
    change record ∈ (history n).records ++
      (scheduledExecution (quantum n) (classical n) (212175 * n)).protocolAfter.records at member
    rcases List.mem_append.mp member with old | recent
    · have bound := ih record old
      exact ⟨bound.1, by omega⟩
    · exact local_record_bounds n record recent

theorem clock (n : Nat) : (history n).lastStart ≤ 212175 * n := by
  cases n with
  | zero => simp [history, Protocol.initial]
  | succ n =>
    change Surface25Protocol.decoder.startAt.toNs program.env + 212175 * n ≤ _
    have start : Surface25Protocol.decoder.startAt.toNs program.env = 202175 := by rfl
    rw [start]
    omega

theorem step (i : Nat) : Protocol.run timing program.env (body i) (history i) =
    some (history (i + 1)) :=
  enter (quantum i) (classical i) (212175 * i) (history i)
    (fun record member _ ↦ (record_bounds i record member).2) (clock i)

theorem run (n : Nat) : Protocol.run timing program.env (operations n) (Protocol.initial []) =
    some (history n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold operations at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Protocol.run_append, ih, Option.bind_some]
    exact step n

theorem complete (n : Nat) : Protocol.complete (history n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact (completeness (quantum n) (classical n) (212175 * n) (history n)).trans ih

theorem records (n : Nat) : (history n).records.length = 624 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (output (quantum n) (classical n) (212175 * n) (history n)).records.length = _
    rw [record_count, ih]
    omega

theorem no_duplicate_writes (n : Nat) : (ProtocolSSA.writes program.env (operations n)).Nodup :=
  ProtocolSSA.all_writes_unique (run n) (by simp [Protocol.initial])

theorem checked (n : Nat) : Protocol.check timing program.env []
    (Materialize.asProgram (operations n)) = some (history n) :=
  ProtocolAssembly.closed timing program.env (operations n) ⟨history n, run n⟩ (complete n)

#verify_clean original_record_bounds
#verify_clean local_record_bounds
#verify_clean record_bounds
#verify_clean clock
#verify_clean step
#verify_clean run
#verify_clean complete
#verify_clean records
#verify_clean no_duplicate_writes
#verify_clean checked
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedProtocol
