import FormalRV.QParamSpecSys.LowerBounds.OperationListFold
import FormalRV.Examples.GE2021Preparation.PrimitiveImportControls

/-! Hand-calculable checks of the bounded fold rules. Repeated lists test resource arithmetic
only: their repeated SSA identities do not claim an admitted execution. The original Budget
example separately proves full admission. Maxima must not add repeated horizons. -/
namespace FormalRV.Examples.GE2021Preparation.FoldControls
open FormalRV.QParamSpecSys OperationListFold PrimitiveImportControls
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem gate_work :
    ProgramResourceBounds.work Budget.timing Budget.program.env [] .gates localOps = 1920 := by
  sys_fold_operations using workRule Budget.timing Budget.program.env [] .gates

theorem supplied_gate_work :
    ProgramResourceBounds.work Budget.timing Budget.program.env [] .gates localOps = 1920 := by
  sys_fold_operations using workRule Budget.timing Budget.program.env [] .gates
    candidates [840, 880, 200, 0]

theorem ancilla_work :
    ProgramResourceBounds.work Budget.timing Budget.program.env [] .ancilla localOps = 57600 := by
  sys_fold_operations using workRule Budget.timing Budget.program.env [] .ancilla

theorem completion :
    TextResourceAudit.completionNs Budget.timing Budget.program.env localOps = 1320 := by
  sys_fold_operations using completionRule Budget.timing Budget.program.env

def slowerGates : SysParams := { Budget.timing with gate1qNs := 80 }

def longerPreparation : SysParams := { Budget.timing with resetNs := 1500 }

theorem slower_gate_work :
    ProgramResourceBounds.work slowerGates Budget.program.env [] .gates localOps = 3840 := by
  sys_fold_operations using workRule slowerGates Budget.program.env [] .gates

-- ceil(1000 / 1500) = 1 qubit/us over 1500 ns, for each of the 48 requests.
theorem preparation_latency_work :
    ProgramResourceBounds.work longerPreparation Budget.program.env [] .ancilla localOps =
      72000 := by
  sys_fold_operations using workRule longerPreparation Budget.program.env [] .ancilla

#verify_clean gate_work
#verify_clean supplied_gate_work
#verify_clean ancilla_work
#verify_clean completion
#verify_clean slower_gate_work
#verify_clean preparation_latency_work
end FormalRV.Examples.GE2021Preparation.FoldControls
