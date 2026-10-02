import FormalRV.Examples.GE2021Readout.ReadoutServices

/-! Cheap capacity changes reuse the full-readout service proof. These machine checks accept
a supplied peak; they are not substitutes for the outstanding full memory/protocol certificate. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutServiceCapacity
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource MachineContract
set_option autoImplicit false
set_option Elab.async false

def tight : Supply :=
  { Input.supply with
    qubits := 2871
    gates := 12
    factories := 0
    decoders := 1 }

def wider : Supply :=
  { tight with
    qubits := 4000
    gates := 24
    decoders := 2
    classicalBitsPerUs := 384
    routedQubitsPerUs := 24
    ancillaQubitsPerUs := 40 }

theorem baseline : MachineContract.check Input.timing program.env Input.supply 2871
    ReadoutAssembly.rootOps (VerifiedResources.factoryDemand []) = true :=
  ReadoutServices.admitted Input.supply 2871 (by decide +kernel)
    (by intro axis; cases axis <;> decide +kernel)

theorem tight_admitted : MachineContract.check Input.timing program.env tight 2871
    ReadoutAssembly.rootOps (VerifiedResources.factoryDemand []) = true :=
  ReadoutServices.admitted tight 2871 (by decide +kernel)
    (by intro axis; cases axis <;> decide +kernel)

theorem wider_admitted : MachineContract.check Input.timing program.env wider 2871
    ReadoutAssembly.rootOps (VerifiedResources.factoryDemand []) = true :=
  ReadoutServices.admitted wider 2871 (by decide +kernel)
    (by intro axis; cases axis <;> decide +kernel)

theorem baseline_routing_floor (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ReadoutAssembly.rootOps candidate)
    (accepted : MachineContract.check Input.timing program.env tight peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    85293000 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := ReadoutLower.every_schedule tight peak candidate same accepted
  change 1023516000 ≤ 12 * _ at bound
  omega

theorem wider_routing_floor (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions ReadoutAssembly.rootOps candidate)
    (accepted : MachineContract.check Input.timing program.env wider peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    42646500 ≤ TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := ReadoutLower.every_schedule wider peak candidate same accepted
  change 1023516000 ≤ 24 * _ at bound
  omega

#verify_clean baseline
#verify_clean tight_admitted
#verify_clean wider_admitted
#verify_clean baseline_routing_floor
#verify_clean wider_routing_floor
end FormalRV.Examples.GE2021Readout.ReadoutServiceCapacity
