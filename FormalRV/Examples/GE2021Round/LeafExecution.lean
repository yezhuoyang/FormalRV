import FormalRV.Examples.GE2021Round.LeafStorage
import FormalRV.Examples.GE2021Round.LeafProtocol
import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch

/-! Ready execution interface of the real distance-27 extraction leaf. The saved lifetime and
protocol proofs are reused directly. Its 728 pending syndrome records remain caller obligations;
this interface intentionally does not claim final program protocol completion. -/
namespace FormalRV.Examples.GE2021Round.LeafExecution
open FormalRV.System.SysProg QParamSpecSys Resource LeafInput ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def inputs := VerifiedResources.dataInputs 729

def saved : ExecutionComposition.Certificate timing program.env leafOps
    (Lifetimes.initial inputs) (Protocol.initial []) 1358 where
  memoryAfter := LeafStorage.reference
  protocolAfter := protocol_leaf.final
  lifetime := LeafStorage.prefix_run
  protocol := protocol_leaf.run
  peakBound := by decide +kernel

theorem ready : ReadyBoundary inputs 353800 1358 saved.memoryAfter saved.protocolAfter := by
  refine ⟨LeafStorage.reference_keys, ?_, by decide +kernel, by decide +kernel,
    saved.peakBound, by decide +kernel⟩
  have checked : saved.memoryAfter.live.all (fun lease ↦ decide (lease.busyUntil ≤ 353800)) =
      true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem pending : Protocol.complete saved.protocolAfter = false ∧
    saved.protocolAfter.records.length = 728 := by decide +kernel

theorem nonempty : leafOps ≠ [] := by decide +kernel

#verify_clean saved
#verify_clean ready
#verify_clean pending
#verify_clean nonempty
end FormalRV.Examples.GE2021Round.LeafExecution
