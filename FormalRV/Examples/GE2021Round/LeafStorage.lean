import FormalRV.Examples.GE2021Round.LeafInput
import FormalRV.Examples.GE2021Round.Lifetimes
import FormalRV.QParamSpecSys.Execution.LifetimePassiveSuffix
import FormalRV.QParamSpecSys.CallExecution.ClosedLifetimeReordering
import FormalRV.QParamSpecSys.CallContracts.CallSummaryAssembly
import FormalRV.QParamSpecSys.CallLeases.LeaseKeyOrdering
import FormalRV.QParamSpecSys.CallLeases.PermutedPrimitiveStorage

/-! Reuse the physical execution once to seal the extraction gadget's local storage
contract. The enclosing decoder is quantum-passive; service and protocol admission remain
separate obligations. The borrowed register is inferred from the actual source instructions. -/
namespace FormalRV.Examples.GE2021Round.LeafStorage
open FormalRV.System.SysProg QParamSpecSys Resource LeafInput Lifetimes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def reference : Ledger := { Resource.ledger with
  lastStart := LifetimePassiveSuffix.clockAfter program.env leafOps 0 }

theorem prefix_run : Lifetimes.run timing program.env leafOps
    (initial (VerifiedResources.dataInputs 729)) = some reference := by
  apply LifetimePassiveSuffix.recover_prefix (rest := [decoder]) (after := Resource.ledger)
  · exact Nat.le_refl _
  · intro op member
    have same : op = decoder := List.mem_singleton.mp member
    subst op
    decide +kernel
  · rw [← partition]
    exact lifetime_checked

#verify_clean prefix_run

-- This is only a candidate permutation of the saved endpoint, not another execution.
-- The equivalence obligations in local_run verify all keys, readiness times, peak and clock.
def localLedger := LeaseKeyOrdering.reorder reference borrowed

theorem reordered_exact : localLedger = LeaseKeyOrdering.reorder reference borrowed := by rfl

theorem reference_keys : reference.live.map Lease.key = VerifiedResources.dataInputs 729 := by rfl

theorem reference_unique : (reference.live.map Lease.key).Nodup := by
  rw [reference_keys]
  exact of_decide_eq_true (VerifiedResources.dataInputs_unique 729)

theorem reference_ports : borrowed.Perm (reference.live.map Lease.key) := by
  rw [reference_keys]
  exact borrowed_data

theorem local_keys : localLedger.live.map Lease.key = borrowed :=
  LeaseKeyOrdering.keys reference_unique reference_ports

theorem private_return : CallLifetimeContract.retained borrowed localLedger = [] :=
  PermutedPrimitiveStorage.no_private_of_keys local_keys

theorem input_preservation : CallLifetimeContract.preservesInputs program.env borrowed leafOps
    localLedger = true := by
  apply PermutedPrimitiveStorage.preserves_of_keys _ local_keys
  simp only [borrowed_data.contains_eq]
  exact PermutedPrimitiveStorage.data_not_released 729 _ (by decide +kernel)

theorem local_run : Lifetimes.run timing program.env leafOps (initial borrowed) =
    some localLedger := by
  apply ClosedLifetimeReordering.run (inputs := borrowed) prefix_run
  · refine ⟨?_, ?_, rfl⟩
    · exact borrowed_data.map (fun key ↦ (⟨key, 0⟩ : Lease))
    · exact borrowed_data.length_eq
  · rw [reordered_exact]
    exact LeaseKeyOrdering.equivalent reference_unique reference_ports
  · intro op member key input
    exact LifetimeSelectionReturn.private_data 729
      (env := program.env) (ops := leafOps) (by decide +kernel)
      op member key (borrowed_data.mem_iff.mp input)
  · simp only [initial, List.map_map, Function.comp_def, List.map_id']
  · rw [reordered_exact]
    exact LeaseKeyOrdering.keys reference_unique reference_ports
  · exact borrowed_data.nodup_iff.mpr
      (of_decide_eq_true (VerifiedResources.dataInputs_unique 729))

#verify_clean local_run

def storage : CallLifetimeContract.Certificate timing program.env specFields
    "surfaceRound" 0 353800 leafOps where
  budget := ⟨1457, 400000⟩
  named := by decide +kernel
  returned := 0
  namedReturn := by decide +kernel
  ledger := localLedger
  lifetime := by rw [ordered, borrowed_exact]; exact local_run
  inputsUnique := by
    rw [ordered, borrowed_exact]
    exact decide_eq_true (borrowed_data.nodup_iff.mpr
      (of_decide_eq_true (VerifiedResources.dataInputs_unique 729)))
  peakBound := by decide +kernel
  interval := by decide +kernel
  runtimeBound := by decide +kernel
  windows := by rw [ordered]; decide +kernel
  inputsPreserved := by rw [ordered, borrowed_exact]; exact input_preservation
  returnedCount := by rw [ordered, borrowed_exact, private_return]; rfl
  returnReady := by
    have same : localLedger.live.Perm reference.live :=
      (LeaseKeyOrdering.equivalent reference_unique reference_ports).live
    exact same.all_eq.trans (by decide +kernel)

def localProof := CallContractAssembly.LocalProof.ofStorage storage

sys_keys privateKeys := (leafOps.flatMap (LifetimeFrame.opened program.env)).eraseDups

theorem opened_exact :
    (leafOps.flatMap (LifetimeFrame.opened program.env)).eraseDups = privateKeys := by
  symm
  dedup_keys_by_parts

def summary : CallMemory.Summary := ⟨0, 353800, borrowed, privateKeys, 1358 - borrowed.length, []⟩

theorem summary_exact : SourceServices.memorySummary storage localProof.memory = summary := by
  apply CallSummaryAssembly.summary_eq
  · unfold SourceServices.localInputs
    rw [ordered, borrowed_exact]
  · exact opened_exact
  · decide +kernel
  · change CallLifetimeContract.retained (SourceServices.localInputs program.env leafOps)
      localLedger = []
    unfold SourceServices.localInputs
    rw [ordered, borrowed_exact]
    exact private_return

#verify_clean storage
#verify_clean localProof
#verify_clean opened_exact
#verify_clean summary_exact
end FormalRV.Examples.GE2021Round.LeafStorage
