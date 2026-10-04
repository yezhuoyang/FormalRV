import FormalRV.Compile.Extraction.MaintenanceQuantum
import FormalRV.Examples.SignedExtraction.five
import FormalRV.Examples.SignedExtraction.five_negative
import FormalRV.Examples.SignedExtraction.yy
import FormalRV.Examples.SignedExtraction.yy_negative

namespace FormalRV.Examples.SignedExtraction.Maintenance
open FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace five
open FormalRV.Examples.SignedExtraction.five

theorem checked : MaintenanceQuantum.check code 5 0 1 program.env dataOps = true := by
  decide +kernel

theorem preserves (ρ : SystemSurgeryQuantum.Density 5)
    (hρ : MaintenanceQuantum.InCode code 5 0 ρ)
    (outcomes : List Bool) (arity : outcomes.length = code.stabs.length) :
    MaintenanceQuantum.run 5 code.stabs.length program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) := by
  simpa only [Nat.one_mul] using MaintenanceQuantum.checked_preserves code 5 0 1
    program.env dataOps checked outcomes (by simpa using arity) ρ hρ

#verify_clean checked
#verify_clean preserves
end five

namespace five_negative
open FormalRV.Examples.SignedExtraction.five_negative

theorem checked : MaintenanceQuantum.check code 5 0 2 program.env dataOps = true := by
  decide +kernel

theorem preserves (ρ : SystemSurgeryQuantum.Density 5)
    (hρ : MaintenanceQuantum.InCode code 5 0 ρ)
    (outcomes : List Bool) (arity : outcomes.length = 2 * code.stabs.length) :
    MaintenanceQuantum.run 5 (2 * code.stabs.length) program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) := by
  exact MaintenanceQuantum.checked_preserves code 5 0 2
    program.env dataOps checked outcomes arity ρ hρ

#verify_clean checked
#verify_clean preserves
end five_negative

namespace yy
open FormalRV.Examples.SignedExtraction.yy

theorem checked : MaintenanceQuantum.check code 2 0 1 program.env dataOps = true := by
  decide +kernel

theorem preserves (ρ : SystemSurgeryQuantum.Density 2)
    (hρ : MaintenanceQuantum.InCode code 2 0 ρ)
    (outcomes : List Bool) (arity : outcomes.length = code.stabs.length) :
    MaintenanceQuantum.run 2 code.stabs.length program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) := by
  simpa only [Nat.one_mul] using MaintenanceQuantum.checked_preserves code 2 0 1
    program.env dataOps checked outcomes (by simpa using arity) ρ hρ

#verify_clean checked
#verify_clean preserves
end yy

namespace yy_negative
open FormalRV.Examples.SignedExtraction.yy_negative

theorem checked : MaintenanceQuantum.check code 2 0 3 program.env dataOps = true := by
  decide +kernel

theorem preserves (ρ : SystemSurgeryQuantum.Density 2)
    (hρ : MaintenanceQuantum.InCode code 2 0 ρ)
    (outcomes : List Bool) (arity : outcomes.length = 3 * code.stabs.length) :
    MaintenanceQuantum.run 2 (3 * code.stabs.length) program.env dataOps outcomes ρ =
      some (if outcomes.any id then 0 else ρ) := by
  exact MaintenanceQuantum.checked_preserves code 2 0 3
    program.env dataOps checked outcomes arity ρ hρ

#verify_clean checked
#verify_clean preserves
end yy_negative

open FormalRV.Examples.SignedExtraction.yy_negative

/-- Resource feasibility cannot establish the sign of the measured source stabilizer. -/
theorem omitted_sign_refused : MaintenanceQuantum.check code 2 0 3 program.env
    (dataOps.filter (fun op ↦ op.kind != .gate1q 3)) = false := by decide +kernel

#verify_clean omitted_sign_refused
end FormalRV.Examples.SignedExtraction.Maintenance
