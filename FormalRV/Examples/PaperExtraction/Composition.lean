import FormalRV.Examples.PaperExtraction.Two

/-! Reconstruct the actual two-round compiler output from two local recognition proofs.
The final source/quantum theorem uses that reconstruction; it does not parse the combined
check circuit again. Resource, ownership and SSA certificates are the existing Two module.
-/
namespace FormalRV.Examples.PaperExtraction.Composition
open FormalRV.Compile FormalRV.System.SysProg
open SystemSurgery
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def firstOps := Two.dataOps.take 60
def secondOps := Two.dataOps.drop 60
def firstChecks := (decodeChecks Two.program.env 8 firstOps).get (by decide +kernel)
def secondChecks := (decodeChecks Two.program.env 8 secondOps).get (by decide +kernel)

theorem first_checked : decodeChecks Two.program.env firstChecks.length firstOps =
    some firstChecks := by decide +kernel

theorem second_checked : decodeChecks Two.program.env secondChecks.length secondOps =
    some secondChecks := by decide +kernel

theorem reconstructed : decodeChecks Two.program.env 16 Two.dataOps =
    some (firstChecks ++ secondChecks) := by
  have composed := decodeChecks_append first_checked second_checked
  have count : (firstChecks ++ secondChecks).length = 16 := by decide +kernel
  rw [count] at composed
  simpa [firstOps, secondOps, List.take_append_drop] using composed

theorem source_checked : SignedExtraction.check Two.source Two.code Two.timing Two.program.env
    Two.dataOps Two.decoder Two.raw = true := by
  have request : DirectExtraction.read Two.source = some Two.request := by decide +kernel
  have order : ScheduledExtraction.executionOrder Two.program.env Two.dataOps = Two.dataOps := by
    cbv
  unfold SignedExtraction.check
  rw [request]
  change (match decodeChecks Two.program.env 16
      (ScheduledExtraction.executionOrder Two.program.env Two.dataOps) with
    | none => false
    | some checks => _) = true
  rw [order, reconstructed]
  decide +kernel

def quantum_branch := SignedExtraction.checked_branch source_checked

#verify_clean first_checked
#verify_clean second_checked
#verify_clean reconstructed
#verify_clean source_checked
#verify_clean quantum_branch
end FormalRV.Examples.PaperExtraction.Composition
