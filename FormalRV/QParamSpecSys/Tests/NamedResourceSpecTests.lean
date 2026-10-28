import FormalRV.QParamSpecSys.Core.Spec

/-!
# Named resource clause syntax controls

This module runs executable syntax controls for named resource clauses (`parseNamedResourceSpecs` and
`parseResource`): scoping, exact units and refusal of malformed clauses. Resource soundness still uses
`AuthoredResourceSpec.Budget.sound`.
-/
namespace FormalRV.QParamSpecSys

private def namedFixture :=
  "resource { ops: 7 }\nspec probe:\n  resource { qubits: 9 total, runtime: 1 us }\n" ++
  "gadget probe() spans 1000 ns:\n"

#eval show IO Unit from do
  unless (parseNamedResourceSpecs namedFixture).toOption ==
      some [("probe_peak_qubits_max", 9), ("probe_runtime_ns_max", 1000)] do
    throw <| IO.userError "named resource scope or exact units changed"
  unless parseResource namedFixture == [("ops", 7)] do
    throw <| IO.userError "gadget budget contaminated top-level resource report"
  for invalid in [
      "spec { probe_peak_qubits_max: 9 }",
      "spec probe:\n  resource { qubits: 9 total, runtime: 1 us }",
      namedFixture ++ "spec probe:\n  resource { qubits: 9 total, runtime: 1 us }",
      namedFixture.replace "runtime: 1 us" "runtime: 1",
      namedFixture.replace "runtime: 1 us" "runtime: 1 total",
      namedFixture.replace "runtime: 1 us" "typo: 1 ns",
      namedFixture.replace "  resource" "resource",
      namedFixture.replace ", runtime: 1 us" "",
      namedFixture.replace "qubits: 9 total" "qubits: 9 total, qubits: 8 total",
      namedFixture ++ "  resource { qubits: 9 total, runtime: 1 us }",
      "spec probe:\n"] do
    unless !(parseNamedResourceSpecs invalid).isOk do
      throw <| IO.userError s!"accepted invalid named resource specification: {invalid}"
  unless (parseNamedResourceSpecs (namedFixture.replace "probe" "!rev!probe")).isOk do
    throw <| IO.userError "generated reverse gadget name rejected"
  -- a factory contract's optional preset error rate, kept in parts per 10^15
  let factory (rate : String) := "spec factory:\n  resource { output_qubits: 9 total, " ++
    "workspace_qubits: 4 total, latency: 5 us, gates: 1 total, decoders: 1 total, " ++
    "classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us, " ++
    s!"error_rate: {rate} }\n"
  for (rate, ppq) in [("2 ppm", 2000000000), ("100 ppb", 100000000), ("544 ppt", 544000),
      ("54400 ppq", 54400)] do
    unless ((parseNamedResourceSpecs (factory rate)).toOption.bind
        (·.lookup "factory_error_rate_ppq")) == some ppq do
      throw <| IO.userError s!"factory error_rate {rate} not kept as {ppq} ppq"
  for invalid in ["5 ns", "0.5 ppb", "7"] do
    unless !(parseNamedResourceSpecs (factory invalid)).isOk do
      throw <| IO.userError s!"accepted factory error_rate {invalid}"
  IO.println "Named system specs: scope/unit normalization, report isolation, 11 refusals and the factory error rate passed"

end FormalRV.QParamSpecSys
