import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25DecoderGroup

/-! Small declaration and immediate-reservation tables for the actual caller. No local memory
contract is imported or evaluated while these finite checks are proved. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25CallerTables
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalSource
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def reservations : List GadgetServices.Reservation := [Surface25LocalServices.parent,
  PrimitiveServiceGroups.reservation timing program.env Surface25LocalServices.extra
    (Materialize.instantiateOp program.witness 0 decoder)]

theorem services : MachineContract.Axis.all.all (fun axis ↦ ServiceSweep.check
    (MachineContract.capacity Surface25ServiceBounds.supply axis)
    (ServiceSweepAdmission.reservations axis reservations)) = true := by decide +kernel

def totals := program.totals.get (by decide +kernel)

theorem totals_bound : program.totals = some totals := by rfl
theorem totals_closed : Materialize.exprClosed program.witness totals.data = true := by rfl
theorem declarations : Materialize.declarationsOK program.witness program.gadgets = true := by rfl
theorem capacity : 1133 ≤ Surface25ServiceBounds.supply.qubits := by decide +kernel
theorem budget_room : 1133 ≤ budget.qubits := by decide +kernel

#verify_clean services
#verify_clean totals_bound
#verify_clean totals_closed
#verify_clean declarations
#verify_clean capacity
#verify_clean budget_room
end FormalRV.Audit.SystemPaperInputs.Surface25CallerTables
