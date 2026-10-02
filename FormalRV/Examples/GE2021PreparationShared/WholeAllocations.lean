import FormalRV.Examples.GE2021PreparationShared.PlacementAllocations
import FormalRV.Examples.GE2021PreparationShared.WholeAdmission

/-! Allocation SSA for the actual preparation, by symbolic bands at each loop
boundary. This history counts retired names and is separate from physical peak. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeAllocations
open FormalRV.System.SysProg QParamSpecSys Materialize WholeTraceSSA
open PreparationProtocol PreparationLoopMemory
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem allocation_prefix (n : Nat) (legal : n ≤ 92) :
    allocations EncoderInput.env ((List.range n).flatMap (fun i ↦ [AllocationLoop.op i])) =
      AllocationLoop.ports n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        allocations_append, ih (by omega)]
      have single : allocations EncoderInput.env [AllocationLoop.op n] = AllocationLoop.added n := by
        change Lifetimes.keysOf EncoderInput.env ((AllocationLoop.count n).eval EncoderInput.env)
          (AllocationLoop.op n).qubits ++ [] ++ [] = _
        rw [AllocationLoop.keys n (by omega), List.append_nil, List.append_nil]
      rw [single]
      exact AllocationLoop.next_ports n (by omega)

theorem encoder : allocations EncoderInput.env EncoderInput.operations = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro op member
  have facts := of_decide_eq_true (List.all_eq_true.mp EncoderInput.no_allocations op member)
  rw [facts.1, facts.2.2]
  rfl

theorem rounds (globals : Bindings) (batch count : Nat) :
    allocations (envOf globals) (PreparationProtocol.rounds globals batch count) =
      (List.range (count*728)).map (fun i ↦ ((Reg.anc, 729+batch*2184+i) : Lifetimes.Key)) := by
  have localHistory (i : Nat) : allocations (envOf globals) (roundOps globals batch i) =
      (List.range 728).map (fun j ↦ ((Reg.anc, 729+batch*2184+i*728+j) : Lifetimes.Key)) := by
    rw [roundOps, PlacementAllocations.placed globals _ _ _ _
      (PreparationLoop.borrowed_private_separate batch i)]
    congr 1
    funext j
    congr 1
    omega
  unfold PreparationProtocol.rounds PublicRecordIterations.operations allocations
  rw [List.flatMap_assoc]
  change (List.range count).flatMap (fun i ↦ allocations (envOf globals) (roundOps globals batch i)) = _
  simp only [localHistory]
  exact ResourceAllocationHistory.bands (729+batch*2184) 728 count

theorem batch (globals : Bindings) (i : Nat) :
    allocations (envOf globals) (batchOps globals i) =
      (List.range 2184).map (fun j ↦ ((Reg.anc, 729+i*2184+j) : Lifetimes.Key)) := by
  rw [batchOps, allocations_append, rounds]
  change _ ++ [] = _
  rw [List.append_nil]

theorem maintenance (globals : Bindings) :
    allocations (envOf globals) (PreparationProtocolSource.operations globals) =
      (List.range 19656).map (fun j ↦ ((Reg.anc, 729+j) : Lifetimes.Key)) := by
  unfold PreparationProtocolSource.operations PublicRecordIterations.operations allocations
  rw [List.flatMap_assoc]
  change (List.range 9).flatMap (fun i ↦ allocations (envOf globals) (batchOps globals i)) = _
  simp only [batch]
  exact ResourceAllocationHistory.bands 729 2184 9

theorem history : allocations EncoderInput.env WholeSource.operations =
    (List.range 20385).map (fun i ↦ ((Reg.anc, i) : Lifetimes.Key)) := by
  have remaining : allocations EncoderInput.env (PreparationProtocolSource.operations []) =
      (List.range 19656).map (fun j ↦ ((Reg.anc, 729+j) : Lifetimes.Key)) := maintenance []
  rw [WholeSource.operations, allocations_append, allocations_append, allocations_append,
    AllocationLoop.operations, allocation_prefix 92 (by decide), encoder, remaining]
  change ((List.range 729).map (fun i ↦ (Reg.anc, i)) ++ []) ++
    (List.range 19656).map (fun i ↦ (Reg.anc, 729+i)) ++ [] = _
  simp only [List.append_nil]
  have ranges : List.range (729+19656) =
      List.range 729 ++ (List.range 19656).map (fun i ↦ 729+i) := List.range_add
  have bands := congrArg (List.map (fun i ↦ (Reg.anc, i))) ranges
  simpa only [List.map_append, List.map_map, Function.comp_def] using bands.symm

theorem actual_history : allocations Input.program.env WholeSource.operations =
    (List.range 20385).map (fun i ↦ ((Reg.anc, i) : Lifetimes.Key)) := by
  rw [(transported_histories (ClosedOperationEnvironment.images EncoderInput.env Input.program.env
    WholeSource.operations WholeWitness.closed)).1, OperandNormalization.qubit_fn, List.map_id, history]

theorem unique : (allocations Input.program.env WholeSource.operations).Nodup := by
  rw [actual_history]
  exact List.nodup_range.map (fun _ _ same ↦ congrArg Prod.snd same)

theorem checked : WholeTraceSSA.check Input.program.env WholeSource.operations = true :=
  WholeTraceSSA.of_histories unique WholeAdmission.ssa

#verify_clean allocation_prefix
#verify_clean encoder
#verify_clean rounds
#verify_clean batch
#verify_clean maintenance
#verify_clean history
#verify_clean actual_history
#verify_clean unique
#verify_clean checked
end FormalRV.Examples.GE2021PreparationShared.WholeAllocations
