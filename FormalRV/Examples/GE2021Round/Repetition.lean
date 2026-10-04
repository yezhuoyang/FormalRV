import FormalRV.Examples.GE2021Round.LeafExecution
import FormalRV.QParamSpecSys.Closed.OpenExecutionIterations
import FormalRV.QParamSpecSys.CallExecution.ReadyExecutionTransport
import FormalRV.QParamSpecSys.Relocation.RegisterOffset

/-! All-count memory and protocol execution for the actual extraction leaf. Each round owns
a fresh ancilla/record frame and borrows the same data at a disjoint time. Its local proof is
transported, not replayed. This supplies the execution part of a future looped source certificate;
service reservations, source binding, global SSA and the final decoder remain separate. -/
namespace FormalRV.Examples.GE2021Round.Repetition
open FormalRV.System.SysProg QParamSpecSys Resource LeafInput ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def quantum (i : Nat) : Reg → Nat := fun reg ↦ if reg == .anc then 728 * i else 0
def classical (i : Nat) : CReg → Nat := fun _ ↦ 728 * i
def mapping (i : Nat) := RegisterOffset.frameRenaming (quantum i) (classical i)
def body (i : Nat) := leafOps.map (RegisterOffset.operation program.env (quantum i) (classical i))

theorem inputs_fixed (i : Nat) : LeafExecution.inputs.map (mapping i).qubit =
    LeafExecution.inputs := by
  simp [LeafExecution.inputs, VerifiedResources.dataInputs, List.map_map, Function.comp_def,
    mapping, RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices, quantum]

def transported (i : Nat) := ReadyExecutionTransport.rename (mapping i)
  (RegisterOffset.images program.env (quantum i) (classical i) leafOps) LeafExecution.saved

def saved (i : Nat) : ExecutionComposition.Certificate timing program.env (body i)
    (Lifetimes.initial LeafExecution.inputs) (Protocol.initial []) 1358 where
  memoryAfter := (transported i).memoryAfter
  protocolAfter := (transported i).protocolAfter
  lifetime := by simpa only [inputs_fixed] using (transported i).lifetime
  protocol := (transported i).protocol
  peakBound := (transported i).peakBound

theorem ready (i : Nat) : ReadyBoundary LeafExecution.inputs 353800 1358
    (saved i).memoryAfter (saved i).protocolAfter := by
  have result := ReadyExecutionTransport.ready (mapping i)
    (RegisterOffset.images program.env (quantum i) (classical i) leafOps)
    LeafExecution.saved LeafExecution.ready
  simpa only [inputs_fixed] using result

theorem local_records : ∀ record ∈ LeafExecution.saved.protocolAfter.records,
    record.key.1 = .syndrome ∧ record.key.2 < 728 := by
  have checked : LeafExecution.saved.protocolAfter.records.all (fun record ↦
      decide (record.key.1 = .syndrome ∧ record.key.2 < 728)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem local_traffic : ∀ op ∈ leafOps, ∀ key ∈ ProtocolFraming.traffic program.env op,
    key.2 < 728 := by
  have checked : leafOps.all (fun op ↦ (ProtocolFraming.traffic program.env op).all
      (fun key ↦ decide (key.2 < 728))) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem traffic_image (i : Nat) (op : SysOp) :
    ProtocolFraming.traffic program.env
        (RegisterOffset.operation program.env (quantum i) (classical i) op) =
      (ProtocolFraming.traffic program.env op).map (mapping i).classical := by
  have image := RegisterOffset.image program.env (quantum i) (classical i) op
  simp only [ProtocolFraming.traffic, image.reads, image.writes, List.map_append]
  rfl

theorem fresh (i j : Nat) (earlier : j < i) (op : SysOp) (member : op ∈ body i)
    (record : Protocol.Record) (produced : record ∈ (saved j).protocolAfter.records) :
    record.key ∉ ProtocolFraming.traffic program.env op := by
  obtain ⟨originalOp, opMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨originalRecord, recordMember, rfl⟩ := List.mem_map.mp produced
  rw [traffic_image]
  intro present
  obtain ⟨key, trafficMember, equal⟩ := List.mem_map.mp present
  have upper := (local_records originalRecord recordMember).2
  have same := congrArg Prod.snd equal
  change key.2 + 728 * i = originalRecord.key.2 + 728 * j at same
  omega

def operations (n : Nat) := (List.range n).flatMap (fun i ↦
  (body i).map (ClockTranslation.operation program.env (353800 * i)))

theorem all_counts (n : Nat) :
    ∃ result : ExecutionComposition.Certificate timing program.env (operations n)
        (Lifetimes.initial LeafExecution.inputs) (Protocol.initial []) 1358,
      ReadyBoundary LeafExecution.inputs (353800 * n) 1358
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = (List.range n).flatMap (fun i ↦
        (ClockTranslation.protocol (353800 * i) (saved i).protocolAfter).records) := by
  apply OpenExecutionIterations.iterations (fun i ↦ 353800 * i)
    (fun _ _ h ↦ Nat.mul_le_mul_left _ h) body saved
  · intro i
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left] using ready i
  · intro i empty
    exact LeafExecution.nonempty (List.map_eq_nil_iff.mp empty)
  · exact (initial_boundary LeafExecution.inputs 1358 (by decide +kernel)).readyOnly
  · intro i op member record present
    simp [Protocol.initial] at present
  · exact fresh

theorem record_count (n : Nat) :
    ((List.range n).flatMap (fun i ↦
      (ClockTranslation.protocol (353800 * i) (saved i).protocolAfter).records)).length = 728 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      change 728 * n + ((LeafExecution.saved.protocolAfter.records.map _).map _).length = _
      rw [List.length_map, List.length_map, LeafExecution.pending.2]
      omega

#verify_clean inputs_fixed
#verify_clean saved
#verify_clean ready
#verify_clean local_records
#verify_clean local_traffic
#verify_clean traffic_image
#verify_clean fresh
#verify_clean all_counts
#verify_clean record_count
end FormalRV.Examples.GE2021Round.Repetition
