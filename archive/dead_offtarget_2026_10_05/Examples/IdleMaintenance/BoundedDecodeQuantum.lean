import FormalRV.Compile.Extraction.MaintenanceQuantum
import FormalRV.Examples.CompiledMaintenance.Source
import FormalRV.Examples.IdleMaintenance.BoundedDecodeScheduled

/-! Ideal stabilizer preservation is separate from the full-trace resource certificates.
The exact partition accounts for decoder jobs instead of silently dropping unknown operations. -/
namespace FormalRV.Examples.IdleMaintenance.BoundedDecodeQuantum
open FormalRV.Compile FormalRV.System.SysProg
open FormalRV.Examples.CompiledMaintenance (sourceCode)

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def circuit := BoundedDecode.raw.take 85

def scheduledCircuit := BoundedDecodeScheduled.ops.filter fun op ↦ match op.kind with
  | .decodeSyndrome _ => false | _ => true

theorem complete_partition :
    BoundedDecode.raw = circuit ++ BoundedDecode.raw.drop 85 ∧
    (BoundedDecode.raw.drop 85).length = 3 ∧
    (BoundedDecode.raw.drop 85).all (fun op ↦ match op.kind with
      | .decodeSyndrome _ => true | _ => false) = true := by decide +kernel

theorem checked : MaintenanceQuantum.check sourceCode 4 0 5
    BoundedDecode.program.env circuit = true := by decide +kernel

theorem scheduled_checked : MaintenanceQuantum.check sourceCode 4 0 5
    BoundedDecodeScheduled.program.env scheduledCircuit = true := by decide +kernel

theorem preserves (ρ : SystemSurgeryQuantum.Density 4)
    (inCode : MaintenanceQuantum.InCode sourceCode 4 0 ρ)
    (outcomes : List Bool) (arity : outcomes.length = 10) :
    MaintenanceQuantum.run 4 10 BoundedDecode.program.env circuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenanceQuantum.checked_preserves sourceCode 4 0 5 BoundedDecode.program.env circuit
    checked outcomes arity ρ inCode

theorem scheduled_preserves (ρ : SystemSurgeryQuantum.Density 4)
    (inCode : MaintenanceQuantum.InCode sourceCode 4 0 ρ)
    (outcomes : List Bool) (arity : outcomes.length = 10) :
    MaintenanceQuantum.run 4 10 BoundedDecodeScheduled.program.env scheduledCircuit outcomes ρ =
      some (if outcomes.any id then 0 else ρ) :=
  MaintenanceQuantum.checked_preserves sourceCode 4 0 5
    BoundedDecodeScheduled.program.env scheduledCircuit scheduled_checked outcomes arity ρ inCode

#verify_clean complete_partition
#verify_clean checked
#verify_clean scheduled_checked
#verify_clean preserves
#verify_clean scheduled_preserves

end FormalRV.Examples.IdleMaintenance.BoundedDecodeQuantum
