import FormalRV.QParamSpecSys.Services.GadgetServiceSpec

/-! Executable parser controls and kernel-checked lookup controls for scoped service profiles. -/
namespace FormalRV.QParamSpecSys.GadgetServiceControls

def entries : List String :=
  ["qubits: 2 total", "runtime: 1500 ns", "gates: 2 total", "factories: 0 total",
   "decoders: 0 total", "classical_data_bandwidth: 0 bits/us",
   "qubit_routing_bandwidth: 0 qubits/us", "ancilla_bandwidth: 0 qubits/us"]

def clause (fields : List String) := "resource { " ++ String.intercalate ", " fields ++ " }"

def fields : List (String × Nat) :=
  [("outer_peak_qubits_max", 2), ("outer_runtime_ns_max", 1500),
   ("outer_reserved_gates", 2), ("outer_reserved_factories", 0),
   ("outer_reserved_decoders", 0), ("outer_reserved_classical_data_bandwidth", 0),
   ("outer_reserved_qubit_routing_bandwidth", 0), ("outer_reserved_ancilla_bandwidth", 0)]

#eval show IO Unit from do
  unless (parseResourceClause "outer" (clause entries)).toOption == some fields do
    throw <| IO.userError "complete service profile did not normalize to the expected fields"
  for index in (List.range 6).map (· + 2) do
    if (parseResourceClause "outer" (clause (entries.eraseIdx index))).isOk then
      throw <| IO.userError "partial service profile was accepted"
  for (before, after) in [("gates: 2 total", "gates: 2"),
      ("gates: 2 total", "gates: 2 ns"),
      ("ancilla_bandwidth: 0 qubits/us", "ancilla_bandwidth: 0 bits/us")] do
    let invalid := entries.map (fun field ↦ if field == before then after else field)
    if (parseResourceClause "outer" (clause invalid)).isOk then
      throw <| IO.userError "missing or incorrect service unit was accepted"
  IO.println "Gadget service syntax: normalization, six missing axes, and three unit refusals passed"

theorem complete_profile :
    GadgetServiceSpec.readProfile fields "outer" =
      some ⟨2, 0, 0, 0, 0, 0⟩ := by decide +kernel

theorem wrong_scope :
    GadgetServiceSpec.readProfile fields "different" = none := by
  decide +kernel

theorem every_missing_axis_rejected :
    ((List.range 6).map (· + 2)).all (fun index ↦
      (GadgetServiceSpec.readProfile (fields.eraseIdx index) "outer").isNone) = true := by
  decide +kernel

theorem duplicate_profile_rejected :
    GadgetServiceSpec.readProfile (fields ++ [("outer_reserved_gates", 2)]) "outer" = none := by
  decide +kernel

theorem legacy_is_not_a_zero_profile :
    GadgetServiceSpec.readProfile (fields.take 2) "outer" = none := by decide +kernel

#verify_clean complete_profile
#verify_clean wrong_scope
#verify_clean every_missing_axis_rejected
#verify_clean duplicate_profile_rejected
#verify_clean legacy_is_not_a_zero_profile
end FormalRV.QParamSpecSys.GadgetServiceControls
