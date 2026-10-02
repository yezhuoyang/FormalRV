import FormalRV.Examples.SystemResources.PauliCall
import FormalRV.Examples.SystemResources.GadgetLoop

/-! Fail-closed controls for the actual corpus artifacts. Larger parameter points and local
gadget contracts remain separate obligations; an admitted one-trip program proves neither. -/

namespace FormalRV.Examples.SystemResources.AdmissionControls

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open AuthoredResourceSpec VerifiedResources

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

theorem missing_witness_refused :
    (StructuredResources.certifyFile 4096 PauliCall.timing PauliCall.supply PauliCall.factories
      {PauliCall.program with witness := []}).isNone = true := by decide +kernel

theorem undeclared_witness_refused :
    (StructuredResources.certifyFile 4096 PauliCall.timing PauliCall.supply PauliCall.factories
      {PauliCall.program with witness :=
        ("extra", 1) :: PauliCall.program.witness}).isNone = true := by
  decide +kernel

/-- The actual call cannot fit a 35-qubit machine: its 36 data inputs already exceed capacity. -/
theorem smaller_pool_refused :
    MachineContract.check PauliCall.timing PauliCall.program.env
      {PauliCall.supply with qubits := 35} PauliCall.ledger.peak PauliCall.ops
      (factoryDemand PauliCall.factories) = false := by decide +kernel

/-- A larger merge instance retains a positive opaque idle extraction and cannot be certified
by pretending that the one-trip example or an unexecuted body establishes its implementation. -/
theorem positive_idle_instance_refused :
    (StructuredResources.certifyFile 4096 GadgetLoop.timing GadgetLoop.supply GadgetLoop.factories
      {GadgetLoop.program with witness := [("n", 2), ("base", 0)]}).isNone = true := by
  decide +kernel

def loadConstBudget := (readBudget PauliCall.specFields "loadConst_").get (by decide +kernel)

/-- This call's complete expanded execution also fits its named gadget budget. This is the
printed n=4,cst=5 instance; it does not quantify over arbitrary arguments or caller frames. -/
theorem loadConst_instance_budget :
    PauliCall.region.ledger.peak ≤ loadConstBudget.qubits ∧
      ∀ window ∈ MachineContract.traceWindows PauliCall.timing PauliCall.program.env
        PauliCall.region.ops, window.2.1 ≤ loadConstBudget.runtimeNs :=
  loadConstBudget.sound PauliCall.region (by decide +kernel)

#verify_clean missing_witness_refused
#verify_clean undeclared_witness_refused
#verify_clean smaller_pool_refused
#verify_clean positive_idle_instance_refused
#verify_clean loadConst_instance_budget

end FormalRV.Examples.SystemResources.AdmissionControls
