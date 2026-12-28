import FormalRV.QParamSpecSys.Certificate.CanonicalFactoryContract

/-!
# Authored and emitted factory contracts read and compared

This module reads the actual authored and emitted factory contracts through the ordinary
specification parser, including frozen copies of earlier discrepancies, and checks all field
equalities in the kernel. `frozen_service_demand_changed` shows that the changed copy drops the
authored gate demand (9 to 0) and `frozen_contract_omitted` that the omitted copy has no contract;
`canonical_emission_matches` reads the canonical emissions back as the authored contract
(`original`), up to the stated workspace and gate differences, and `full_injection_contract_present`
gives the contract of the full injection path.
-/

namespace FormalRV.Examples.DeliveryPorts.CanonicalContractAudit

open FormalRV.QParamSpecSys AuthoredResourceSpec

sys_contract_fields authored "spec" from
  "FormalRV/Examples/DeliveryPorts/ContractBefore/changed_services.factory"
sys_contract_fields changed "spec" from
  "FormalRV/Examples/DeliveryPorts/ContractBefore/changed_services.sysprog"
sys_contract_fields omitted "spec" from
  "FormalRV/Examples/DeliveryPorts/ContractBefore/omitted.sysprog"

def original := (readFactory authored 0).get (by decide +kernel)
def corrupted := (readFactory changed 0).get (by decide +kernel)

theorem frozen_service_demand_changed :
    original.services.gates = 9 ∧ corrupted.services.gates = 0 := by decide +kernel

theorem frozen_contract_omitted : readFactory omitted 0 = none := by decide +kernel

sys_contract_fields canonical0 "spec" from
  "FormalRV/Examples/DeliveryPorts/CanonicalContracts/canonical_0.sysprog"
sys_contract_fields canonical1 "spec" from
  "FormalRV/Examples/DeliveryPorts/CanonicalContracts/canonical_1.sysprog"
sys_contract_fields canonical2 "spec" from
  "FormalRV/Examples/DeliveryPorts/CanonicalContracts/canonical_2.sysprog"
sys_contract_fields canonical3 "spec" from
  "FormalRV/Examples/DeliveryPorts/CanonicalContracts/canonical_3.sysprog"

theorem canonical_emission_matches :
    readFactory canonical0 0 = some original ∧
    readFactory canonical1 0 = some original ∧
    readFactory canonical2 0 = some { original with workspaceQubits := 17 } ∧
    readFactory canonical3 0 = some { original with
      services := { original.services with gates := 13 } } := by decide +kernel

-- Full public rotation → QPPM → QEC → system path, including retained correction control.
#sys_roundtrip "FormalRV/Examples/DeliveryPorts/CanonicalContracts/full_injection.sysprog"
sys_contract_fields injection "spec" from
  "FormalRV/Examples/DeliveryPorts/CanonicalContracts/full_injection.sysprog"

theorem full_injection_contract_present :
    readFactory injection 0 = some
      { state := 0, outputQubits := 7, workspaceQubits := 14, minimumLatencyNs := 19,
        services :=
          { gates := 0, decoders := 0, classicalBitsPerUs := 0, routedQubitsPerUs := 0 } } := by
  decide +kernel

#verify_clean frozen_service_demand_changed
#verify_clean frozen_contract_omitted
#verify_clean canonical_emission_matches
#verify_clean full_injection_contract_present

end FormalRV.Examples.DeliveryPorts.CanonicalContractAudit
