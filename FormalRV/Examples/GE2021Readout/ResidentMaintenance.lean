import FormalRV.Examples.GE2021Readout.MaintenanceCall

/-! The resident-port partition for an arbitrary maintained data patch. All other data and
the 55 live surgery ancillas remain allocated throughout the opaque maintenance call. -/
namespace FormalRV.Examples.GE2021Readout.ResidentMaintenance
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Lifetimes
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

def beforeData (left : Nat) : List Key := (List.range left).map (fun i ↦ (.data, i))
def afterData (left right : Nat) : List Key :=
  (List.range right).map (fun i ↦ (.data, left+729+i))
def foreign (left right : Nat) : List Key :=
  beforeData left ++ afterData left right ++ ActiveExtractionExecution.ancillas
def ports (left right : Nat) : List Key :=
  VerifiedResources.dataInputs (left+729+right) ++ ActiveExtractionExecution.ancillas

theorem count (left right : Nat) : (foreign left right).length+1358 = left+right+1413 := by
  simp [foreign, beforeData, afterData, ActiveExtractionExecution.ancillas]
  omega

theorem partition (left right : Nat) :
    (ports left right).Perm (foreign left right ++ MaintenanceIterations.inputs left) := by
  have split : VerifiedResources.dataInputs (left+729+right) =
      beforeData left ++ MaintenanceIterations.inputs left ++ afterData left right := by
    simp only [VerifiedResources.dataInputs, beforeData, afterData, MaintenanceIterations.inputs,
      List.range_add, List.map_append, List.map_map, Function.comp_def]
    simp only [Nat.add_comm]
  have swap := (List.perm_append_comm
    (l₁ := MaintenanceIterations.inputs left)
    (l₂ := afterData left right ++ ActiveExtractionExecution.ancillas)).append_left
    (beforeData left)
  simpa only [ports, foreign, split, List.append_assoc] using swap

theorem away (left right ancilla : Nat) (fresh : 55 ≤ ancilla) :
    ∀ lease ∈ (initial (foreign left right)).live,
      ExtractionFrame.outside left ancilla lease := by
  intro lease member
  obtain ⟨key, present, rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp present with others | anc
  · rcases List.mem_append.mp others with earlier | later
    · obtain ⟨i, bounded, rfl⟩ := List.mem_map.mp earlier
      refine ⟨fun _ ↦ Or.inl (List.mem_range.mp bounded), ?_⟩
      intro impossible; cases impossible
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp later
      refine ⟨fun _ ↦ Or.inr (Nat.le_add_right _ _), ?_⟩
      intro impossible; cases impossible
  · obtain ⟨i, bounded, rfl⟩ := List.mem_map.mp anc
    refine ⟨?_, ?_⟩
    · intro impossible; cases impossible
    · intro _
      exact (List.mem_range.mp bounded).trans_le fresh

/-- Arithmetic on the interface replaces rechecking the caller's large allocation ledger. -/
theorem enter (n left right ancilla syndrome epoch : Nat) (positive : 0 < n)
    (fresh : 55 ≤ ancilla) (memory : Ledger) (history : Protocol.State)
    (before : ReadyPortExecution.Boundary (ports left right) epoch (left+right+1413)
      memory history)
    (older : ∀ record ∈ history.records, ActivePrefixHistory.Below syndrome record.key) :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (MaintenanceIterations.operations n left ancilla syndrome epoch) memory history
        (left+right+1413),
      ReadyPortExecution.Boundary (ports left right) (1073400*n+epoch) (left+right+1413)
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+2184*n ∧
      (∀ record ∈ result.protocolAfter.records,
        ActivePrefixHistory.Below (syndrome+2184*n) record.key) ∧
      Protocol.complete result.protocolAfter = Protocol.complete history ∧
      ∃ newRecords, result.protocolAfter.records = history.records ++ newRecords := by
  have ready : ReadyPortExecution.Boundary (ports left right) epoch
      ((foreign left right).length+1358) memory history := by rwa [count]
  have result := MaintenanceCall.enter n left ancilla syndrome epoch positive
    (foreign left right) (ports left right) memory history ready
    (partition left right) (away left right ancilla fresh) older
  rwa [count] at result

#verify_clean count
#verify_clean partition
#verify_clean away
#verify_clean enter
end FormalRV.Examples.GE2021Readout.ResidentMaintenance
