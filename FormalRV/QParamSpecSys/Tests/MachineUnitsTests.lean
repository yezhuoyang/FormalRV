import FormalRV.QParamSpecSys.Core.MachineUnits

/-!
# Machine-unit parser regressions

This module runs executable regressions for the machine-unit parser of `MachineUnits` through
`expectUnits`. These test the text boundary, not resource admission.
-/
namespace FormalRV.QParamSpecSys

private def expectUnits [BEq α] (label : String) (actual expected : Except String α) : IO Unit := do
  let same := match actual, expected with
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false
  unless same do throw <| IO.userError s!"machine units regression: {label}"

#eval show IO Unit from do
  expectUnits "canonical block"
    (parseMachineBlock "machine { measure_ns: 550 ns, qubits: 9 total }")
    (.ok [("measure_ns", 550), ("qubits", 9)])
  expectUnits "microseconds" (parseMachineQuantity "route_latency_ns" "1 us") (.ok 1000)
  expectUnits "ancilla bandwidth" (parseMachineQuantity "ancilla_bandwidth" "64 qubits/us")
    (.ok 64)
  unless !(parseMachineQuantity "ancilla_bandwidth" "64 bits/us").isOk do
    throw <| IO.userError "ancilla preparation accepted classical bandwidth units"
  unless !(parseMachineQuantity "ancilla_bandwidth" "64").isOk do
    throw <| IO.userError "ancilla preparation accepted missing units"
  expectUnits "exact 1500 us" (parseMachineQuantity "gate2q_ns" "1500 us") (.ok 1500000)
  expectUnits "missing unit" (parseMachineQuantity "measure_ns" "550")
    (.error "machine: missing unit (field `measure_ns`)")
  expectUnits "wrong dimension" (parseMachineQuantity "measure_ns" "550 total")
    (.error "machine: wrong dimension `total`; expected ns (field `measure_ns`)")
  expectUnits "unknown unit" (parseMachineQuantity "classical_data_bandwidth" "64 checks/cycle")
    (.error "machine: unknown unit `checks/cycle` (field `classical_data_bandwidth`)")
  unless !(parseMachineQuantity "qubit_routing_bandwidth" "16 bits/us").isOk do
    throw <| IO.userError "routing accepted classical bandwidth units"
  unless !(parseMachineBlock "machine { qubits: 9 total, qubits: 8 total }").isOk do
    throw <| IO.userError "duplicate machine field accepted"
  unless !(parseMachineBlock "machine { measure_ns: 0.5 us }").isOk do
    throw <| IO.userError "fractional machine value accepted"
  unless !(parseMachineBlock "machine { typo: 9 total }").isOk do
    throw <| IO.userError "unknown machine field accepted"
  expectUnits "multiline"
    (parseMachineUnits "machine { qubits: 9 total,\n measure_ns: 1 us } # note")
    (.ok [("qubits", 9), ("measure_ns", 1000)])
  unless !(parseMachineUnits "machine { qubits: 9 total }\nmachine { qubits: 8 total }").isOk do
    throw <| IO.userError "duplicate machine declaration accepted"
  for key in ["cycle_ns", "factory_tiles"] do
    unless (machineUnit key).isNone do
      throw <| IO.userError s!"removed machine input accepted: {key}"
  IO.println "Machine units: 17 executable Lean parser controls passed"

end FormalRV.QParamSpecSys
