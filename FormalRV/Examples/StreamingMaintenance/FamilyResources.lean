import FormalRV.Examples.StreamingMaintenance.LocalBatches
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! Arbitrarily many streamed batches reuse six saved local executions. The private ancilla
and syndrome intervals are fresh, while the same four data qubits remain live. The last batch
can be shorter. These are physical certificates for the transported local instruction lists;
the all-count equality with the full parsed nested source is a separate obligation.
-/
namespace FormalRV.Examples.StreamingMaintenance.FamilyResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SourceTiming (Variant capacity latency)
open LocalBatches (env timing supply inputs base duration profile)
open ClosedExecutionEpoch ClosedExecutionFamilies GadgetServices
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def batchSize (v : Variant) (n i : Nat) := min (capacity v) (max 1 (n - i * capacity v))

theorem size_valid (v : Variant) (n i : Nat) : LocalBatches.valid v (batchSize v n i) := by
  have positive : 0 < capacity v := by cases v <;> decide
  simp only [LocalBatches.valid, batchSize]
  constructor
  · exact lt_min positive (by omega)
  · exact Nat.min_le_left _ _

theorem size_actual (v : Variant) (n i : Nat) (present : i < DecodeBatching.jobs n (capacity v)) :
    batchSize v n i = DecodeBatching.size n (capacity v) i := by
  have positive := DecodeBatching.positive_size (rounds := n) (capacity := capacity v)
    (index := i) (by cases v <;> decide) present
  unfold batchSize DecodeBatching.size at *
  have remaining : 1 ≤ n - i * capacity v := by omega
  rw [max_eq_right remaining]

def quantum (offset : Nat) : Reg → Nat | .anc => offset | _ => 0
def classical (offset : Nat) : CReg → Nat | .syndrome => offset | _ => 0
def rho (offset : Nat) := RegisterOffset.frameRenaming (quantum offset) (classical offset)
def relocate (offset : Nat) := RegisterOffset.operation env (quantum offset) (classical offset)
def offset (v : Variant) (i : Nat) := 2 * (i * capacity v)
def pitch (v : Variant) := capacity v * 7700 + latency v
def localOps (v : Variant) (n i : Nat) :=
  (base v (batchSize v n i)).map (relocate (offset v i))

theorem initial_image (amount : Nat) :
    IdentityTransport.memory (rho amount) (Lifetimes.initial inputs) =
      Lifetimes.initial inputs := by rfl

def saved (v : Variant) (n i : Nat) :
    ExecutionComposition.Certificate (timing v) env (localOps v n i)
      (Lifetimes.initial inputs) (Protocol.initial []) 5 where
  memoryAfter := IdentityTransport.memory (rho (offset v i))
    (LocalBatches.saved v (batchSize v n i) (size_valid v n i)).memoryAfter
  protocolAfter := IdentityTransport.protocol (rho (offset v i))
    (LocalBatches.saved v (batchSize v n i) (size_valid v n i)).protocolAfter
  lifetime := by
    have result := IdentityTransport.memory_run (rho (offset v i)) (timing v)
      (RegisterOffset.images env (quantum (offset v i)) (classical (offset v i))
        (base v (batchSize v n i)))
      (Lifetimes.initial inputs)
    rw [initial_image, (LocalBatches.saved v (batchSize v n i) (size_valid v n i)).lifetime]
      at result
    exact result
  protocol := by
    have result := IdentityTransport.protocol_run (rho (offset v i)) (timing v)
      (RegisterOffset.images env (quantum (offset v i)) (classical (offset v i))
        (base v (batchSize v n i)))
      (Protocol.initial [])
    rw [(LocalBatches.saved v (batchSize v n i) (size_valid v n i)).protocol] at result
    exact result
  peakBound := (LocalBatches.saved v (batchSize v n i) (size_valid v n i)).peakBound

theorem returned (v : Variant) (n i : Nat) :
    Boundary inputs (pitch v) 5 (saved v n i).memoryAfter (saved v n i).protocolAfter := by
  have localReturn := LocalBatches.returned v (batchSize v n i) (size_valid v n i)
  have deadline : duration v (batchSize v n i) ≤ pitch v :=
    Nat.add_le_add_right (Nat.mul_le_mul_right 7700 (size_valid v n i).2) _
  refine ⟨?_, ?_, localReturn.memoryClock.trans deadline, localReturn.sane,
    localReturn.peak, localReturn.protocolClock.trans deadline, ?_⟩
  · change ((LocalBatches.saved v (batchSize v n i) (size_valid v n i)).memoryAfter.live.map
      (IdentityTransport.lease (rho (offset v i)))).map Lifetimes.Lease.key = inputs
    have image := congrArg (List.map (rho (offset v i)).qubit) localReturn.keys
    simpa only [List.map_map, Function.comp_def, IdentityTransport.lease] using image
  · intro lease member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact (localReturn.ready original present).trans deadline
  · exact (IdentityTransport.protocol_complete _ _).trans localReturn.complete

def group (v : Variant) (n i : Nat) :
    CertifiedGroup (timing v) env (VerifiedResources.factoryDemand []) :=
  IdentityTransport.group (rho (offset v i)) (timing v) []
    (LocalBatches.group v (batchSize v n i) (size_valid v n i)) (localOps v n i)
    (RegisterOffset.images env (quantum (offset v i)) (classical (offset v i)) _)

def allowed (v : Variant) (i : Nat) (key : Protocol.RecordKey) :=
  key.1 = .syndrome ∧ key.2 < offset v i

theorem retained (v : Variant) (i : Nat) (key : Protocol.RecordKey)
    (past : allowed v i key) : allowed v (i + 1) key := by
  refine ⟨past.1, ?_⟩
  have bound := past.2
  unfold offset at *
  have increasing := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (capacity v) (Nat.le_succ i))
  exact bound.trans_le increasing

theorem produced (v : Variant) (n i : Nat) :
    History (allowed v (i + 1)) (saved v n i).protocolAfter := by
  intro record member
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  have keys := (LocalBatches.record_range v (batchSize v n i) (size_valid v n i)).1
  have found : original.key ∈ (LocalBatches.saved v (batchSize v n i)
      (size_valid v n i)).protocolAfter.records.map Protocol.Record.key :=
    List.mem_map.mpr ⟨original, present, rfl⟩
  rw [keys] at found
  obtain ⟨slot, inside, key⟩ := List.mem_map.mp found
  have bound := List.mem_range.mp inside
  have sizeBound := (size_valid v n i).2
  dsimp only [allowed, IdentityTransport.record, rho, RegisterOffset.frameRenaming,
    IdentityTransport.Renaming.ofIndices]
  rw [← key]
  simp only [classical, offset]
  constructor
  · trivial
  · nlinarith

theorem fresh (v : Variant) (n i : Nat) (op : SysOp) (member : op ∈ localOps v n i)
    (key : Protocol.RecordKey) (past : allowed v i key) :
    key ∉ ProtocolFraming.traffic env op := by
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  have traffic : ProtocolFraming.traffic env (relocate (offset v i) original) =
      (ProtocolFraming.traffic env original).map (rho (offset v i)).classical := by
    simp only [ProtocolFraming.traffic, relocate, RegisterOffset.operation,
      RegisterOffset.record_keys env (quantum (offset v i)), List.map_append, rho]
  rw [traffic]
  intro touched
  obtain ⟨localKey, localMember, equal⟩ := List.mem_map.mp touched
  have localRange := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (LocalBatches.record_range v (batchSize v n i) (size_valid v n i)).2 original present)
    localKey localMember)
  have bound := past.2
  rw [← equal] at bound
  change localKey.2 + classical (offset v i) localKey.1 < offset v i at bound
  rw [localRange.1] at bound
  simp only [classical] at bound
  omega

theorem static (v : Variant) (n i : Nat) :
    (localOps v n i).all (VerifiedResources.supported env) = true ∧
      (localOps v n i).all (VerifiedResources.factoryFits (timing v) env []) = true ∧
      (localOps v n i).all (MachineContract.timed (timing v) env) = true ∧
      localOps v n i ≠ [] := by
  have original := LocalBatches.static v (batchSize v n i) (size_valid v n i)
  have timed (op : SysOp) :
      MachineContract.timed (timing v) env (relocate (offset v i) op) =
        MachineContract.timed (timing v) env op := by
    cases kind : op.kind <;>
      simp only [MachineContract.timed, relocate, RegisterOffset.operation, kind, List.isEmpty_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [localOps, relocate, List.all_map, Function.comp_def,
      RegisterOffsetAdmission.supported] using original.1
  · simpa only [localOps, relocate, List.all_map, Function.comp_def,
      RegisterOffsetAdmission.factory] using original.2.1
  · simpa only [localOps, List.all_map, Function.comp_def, timed] using original.2.2.1
  · intro empty
    exact original.2.2.2 (List.map_eq_nil_iff.mp empty)

def scheduled (v : Variant) (n : Nat) :=
  (List.range (DecodeBatching.jobs n (capacity v))).flatMap (fun i ↦
    (localOps v n i).map (ClockTranslation.operation env (i * pitch v)))

theorem every_count (v : Variant) (n : Nat) :
    ∃ result : VerifiedResources.Certificate (timing v) env (supply v) [] 4
        (Materialize.asProgram (scheduled v n)),
      result.ops = scheduled v n ∧
        AuthoredResourceSpec.Budget.check
          ⟨5, StreamingDecode.completion n (capacity v) 7700 (latency v)⟩ result = true := by
  obtain ⟨result, exactOps, coarse⟩ := ClosedFamilyResources.certified
    (fun i ↦ i * pitch v) (fun _ _ h ↦ Nat.mul_le_mul_right _ h) (by simp)
    (group v n) (allowed v) (DecodeBatching.jobs n (capacity v))
    (fun i _ ↦ saved v n i)
    (fun i _ ↦ by simpa only [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      using returned v n i)
    (fun i _ ↦ (static v n i).2.2.2) (fun i _ ↦ retained v i)
    (fun i _ ↦ produced v n i) (fun i _ ↦ fresh v n i)
    (fun i _ ↦ ⟨rfl, by
      change duration v (batchSize v n i) ≤ (i + 1) * pitch v - i * pitch v
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (size_valid v n i).2) _⟩)
    (fun _ _ ↦ (LocalBatches.machine_fits v).2) (by decide) (LocalBatches.machine_fits v).1
    (fun i _ ↦ (static v n i).1) (fun i _ ↦ (static v n i).2.1)
    (fun i _ ↦ (static v n i).2.2.1)
  have finish : TextResourceAudit.completionNs (timing v) env result.ops ≤
      StreamingDecode.completion n (capacity v) 7700 (latency v) := by
    rw [exactOps]
    apply IterationResources.completion
      (fun i ↦ ClockTranslation.group (i * pitch v) (group v n i))
    intro i present
    change duration v (batchSize v n i) + i * pitch v ≤ _
    rw [size_actual v n i present]
    simpa only [duration, pitch, StreamingDecode.decodeFinish, StreamingDecode.decodeStart,
      StreamingDecode.batchStart, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      StreamingDecode.bounded_completion n (capacity v) 7700 (latency v) i
        (by cases v <;> decide) present
  refine ⟨result, exactOps, ?_⟩
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq] at coarse ⊢
  exact ⟨coarse.1, List.all_eq_true.mpr (fun window member ↦ decide_eq_true
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp finish window member))⟩

#verify_clean size_valid
#verify_clean size_actual
#verify_clean initial_image
#verify_clean saved
#verify_clean returned
#verify_clean retained
#verify_clean produced
#verify_clean fresh
#verify_clean static
#verify_clean every_count
end FormalRV.Examples.StreamingMaintenance.FamilyResources
