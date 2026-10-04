import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec

/-!
Two explicit provisional machine profiles. The text owns all numbers. The requested capacities
and latencies are combined with authored bandwidth/factory assumptions, not paper attributions.
Both readers are tied to those exact files; capacities never come from an inferred demand.
-/

namespace FormalRV.Examples.FTQVM.MachineSpec

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamSpecSys.AuthoredResourceSpec

#sys_roundtrip "FormalRV/Examples/FTQVM/space_efficient.sysprog"
#sys_roundtrip "FormalRV/Examples/FTQVM/time_efficient.sysprog"
sys_def space from "FormalRV/Examples/FTQVM/space_efficient.sysprog"
sys_def fast from "FormalRV/Examples/FTQVM/time_efficient.sysprog"
sys_contract_text spaceText from "FormalRV/Examples/FTQVM/space_efficient.sysprog"
sys_contract_text fastText from "FormalRV/Examples/FTQVM/time_efficient.sysprog"

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_contract_fields spaceFields "machine" from "FormalRV/Examples/FTQVM/space_efficient.sysprog"
sys_contract_fields fastFields "machine" from "FormalRV/Examples/FTQVM/time_efficient.sysprog"
sys_contract_fields specs "spec" from "FormalRV/Examples/FTQVM/space_efficient.sysprog"
sys_contract_fields fastSpecs "spec" from "FormalRV/Examples/FTQVM/time_efficient.sysprog"

-- Executable reader checks are distinct from the kernel-checked resource theorems below.
#guard parseBlockKV "machine" spaceText = spaceFields
#guard parseBlockKV "machine" fastText = fastFields
#guard parseBlockKV "spec" spaceText = specs
#guard parseBlockKV "spec" fastText = fastSpecs

def timing : SysParams := (HeaderTiming.read space.header).get (by decide +kernel)
def spaceSupply : MachineContract.Supply :=
  (MachineContract.supplyOf spaceFields).toOption.get (by decide +kernel)
def fastSupply : MachineContract.Supply :=
  (MachineContract.supplyOf fastFields).toOption.get (by decide +kernel)
def factory : VerifiedResources.FactoryFootprint := (readFactory specs 0).get (by decide +kernel)
def factories := [factory]

theorem space_machine_declared : machineBinds spaceFields space timing spaceSupply = true := by
  decide +kernel

theorem fast_machine_declared : machineBinds fastFields fast timing fastSupply = true := by
  decide +kernel

theorem actual_capacities : spaceSupply = ⟨9739, 5, 1, 5, 64, 16, 64⟩ ∧
    fastSupply = ⟨102000, 5, 1160, 1160, 64, 16, 64⟩ := by decide +kernel

theorem actual_timings : timing =
    ⟨25000, 50000, 550000, 250000, 1000000, 1000000, 120000000, 1000000⟩ := by decide +kernel

theorem factory_assumptions : factory = ⟨0, 7, 128, 120000000, ⟨1, 1, 8, 2⟩⟩ := by decide +kernel

/-- Comparing machines does not silently replace the program, witness or gadget contracts. -/
theorem same_program_and_specs : space.body = fast.body ∧ space.gadgets = fast.gadgets ∧
    space.totals = fast.totals ∧ space.witness = fast.witness ∧
    specs = fastSpecs := by decide +kernel

#verify_clean space_machine_declared
#verify_clean fast_machine_declared
#verify_clean actual_capacities
#verify_clean actual_timings
#verify_clean factory_assumptions
#verify_clean same_program_and_specs

end FormalRV.Examples.FTQVM.MachineSpec
