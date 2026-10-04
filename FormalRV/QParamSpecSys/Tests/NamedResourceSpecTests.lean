import FormalRV.QParamSpecSys.Core.Spec

/-! Executable syntax controls; resource soundness still uses AuthoredResourceSpec.Budget.sound. -/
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
  IO.println "Named system specs: scope/unit normalization, report isolation and 11 refusals passed"

end FormalRV.QParamSpecSys
