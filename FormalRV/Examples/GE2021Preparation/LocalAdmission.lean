import FormalRV.Examples.GE2021Preparation.Trace
import FormalRV.QParamSpecSys.Certificate.OperationListChecks
import FormalRV.QParamSpecSys.Certificate.StructuredResources

/-! Instruction support, factory contracts and declared identity bounds for the complete
preparation trace. These local facts accompany the source, timing and service proofs; they
do not replace the separate ownership and routing/decoding execution certificates. -/
namespace FormalRV.Examples.GE2021Preparation.LocalAdmission
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.operationChecks.progressFile
  "compiler/_scratch/resource-review/ge2021-local-admission-stage.txt"

def totals : Totals := ⟨.lit 0, .lit 20385, .lit 19656, .lit 19656⟩

theorem declared : program.totals = some totals := by decide +kernel

theorem witness : StructuredResources.witnessDeclared program = true := by decide +kernel

theorem widths_closed : StructuredResources.totalsClosed program totals = true := by decide +kernel

theorem timing_header : VerifiedResources.timingMatchesHeader timing program.header = true :=
  by decide +kernel

theorem local_checks : ops.all (fun op ↦
    VerifiedResources.supported program.env op &&
      VerifiedResources.factoryFits timing program.env [] op &&
      VerifiedResources.withinDeclarations program.env totals op) = true := by
  sys_check_operations

theorem supported : ops.all (VerifiedResources.supported program.env) = true := by
  apply List.all_eq_true.mpr
  intro op member
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp local_checks op member)).1).1

theorem factories : ops.all (VerifiedResources.factoryFits timing program.env []) = true := by
  apply List.all_eq_true.mpr
  intro op member
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp local_checks op member)).1).2

theorem bounds : ops.all (VerifiedResources.withinDeclarations program.env totals) = true := by
  apply List.all_eq_true.mpr
  intro op member
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp local_checks op member)).2

#verify_clean declared
#verify_clean witness
#verify_clean widths_closed
#verify_clean timing_header
#verify_clean local_checks
#verify_clean supported
#verify_clean factories
#verify_clean bounds
end FormalRV.Examples.GE2021Preparation.LocalAdmission
