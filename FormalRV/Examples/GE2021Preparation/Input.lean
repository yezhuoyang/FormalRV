import FormalRV.QParamSpecSys.Commands.SharedSource
import FormalRV.QParamSpecSys.Certificate.ResourceReflection

/-! The entire compiled preparation file, retained as shared source data. Resource
admission and bounds are separate proofs over this exact imported program. -/
namespace FormalRV.Examples.GE2021Preparation.Input
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option sys.sharedSource.progressFile "compiler/_scratch/resource-review/ge2021-input-stage.txt"

sys_def_shared program from "FormalRV/Examples/GE2021Preparation/input.sysprog"
#eval IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-input-stage.txt" "machine fields"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/GE2021Preparation/input.sysprog"
#eval IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-input-stage.txt" "program fields"
sys_contract_fields specFields "spec" from "FormalRV/Examples/GE2021Preparation/input.sysprog"

#eval IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-input-stage.txt" "machine proofs"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def budget := (AuthoredResourceSpec.readBudget specFields).get (by decide +kernel)

theorem machine_bound :
    AuthoredResourceSpec.machineBinds machineFields program timing supply = true :=
  by decide +kernel

theorem program_budget : budget.qubits = 1457 ∧ budget.runtimeNs = 9813580 := by decide +kernel

-- Import fidelity is an executable check, independent of the resource proofs below it.
#eval IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-input-stage.txt" "source fidelity"
#eval do
  let text ← FormalRV.QParamSpec.Core.SourceLoad.loadProg
    "FormalRV/Examples/GE2021Preparation/input.sysprog"
  let .ok parsed := FormalRV.QParamSys.Parser.parseFile text
    | throw (IO.userError "preparation source parse failed")
  unless decide (program.header = parsed.header) && decide (program.params = parsed.params) &&
      decide (program.witness = parsed.witness) && decide (program.totals = parsed.totals) &&
      program.gadgets.isEmpty && parsed.gadgets.isEmpty do
    throw (IO.userError "shared preparation file metadata differs from the complete input file")
  -- Compare every primitive field directly, retaining the parser's exact sequence shape.
  -- This avoids constructing two complete pretty-printed copies of the large source.
  let mut left := program.body
  let mut right := parsed.body
  let mut count : Nat := 0
  while true do
    match left, right with
    | .seq (.op a) rest, .seq (.op b) tail =>
      unless decide (a = b) do throw (IO.userError s!"source instruction {count} differs")
      left := rest
      right := tail
      count := count + 1
    | .op a, .op b =>
      unless decide (a = b) do throw (IO.userError s!"source instruction {count} differs")
      count := count + 1
      break
    | .skip, .skip => break
    | _, _ => throw (IO.userError "preparation source is not the same canonical primitive spine")
  unless count == 166868 do
    throw (IO.userError "shared preparation source lost an instruction")
  IO.println "PASS: complete shared preparation source, 166868 instructions"

#verify_clean machine_bound
#verify_clean program_budget
end FormalRV.Examples.GE2021Preparation.Input
