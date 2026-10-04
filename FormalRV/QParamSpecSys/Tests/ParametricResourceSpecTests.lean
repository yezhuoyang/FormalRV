import FormalRV.QParamSpecSys.Certificate.ParametricResourceSpec

namespace FormalRV.QParamSpecSys.ParametricResourceSpecTests
open FormalRV.QEC.Parametric ParametricResourceSpec

-- As in MachineUnitsTests, these exercise the executable text boundary. String parsing
-- is not assumed kernel-reducible; the actual resource theorems live in SymbolicSpecification.
#eval show IO Unit from do
  unless (quantity "gate1q_ns" "2^3^2 ns").toOption ==
      some (.pow (.lit 2) (.pow (.lit 3) (.lit 2))) do
    throw <| IO.userError "resource power associativity"
  unless (quantity "gate1q_ns" "(3+2*n) us").toOption ==
      some (.mul (.lit 1000) (.add (.lit 3) (.mul (.lit 2) (.var "n")))) do
    throw <| IO.userError "resource unit conversion"
  unless (quantity "gate1q_ns" "3+n").toOption.isNone do
    throw <| IO.userError "resource accepted missing unit"
  unless (quantity "gate1q_ns" "3+n total").toOption.isNone do
    throw <| IO.userError "resource accepted wrong dimension"
  unless (clause "pulse" ["n"] "resource { qubits: 1 total, runtime: 100*i ns }").toOption.isNone do
    throw <| IO.userError "resource captured caller variable"
  unless (clause "pulse" ["n", "table"]
      "resource { qubits: 1 total, runtime: table[n] ns }").toOption.isNone do
    throw <| IO.userError "resource accepted non-scalar quantity"
  IO.println "Parametric resource syntax: 6 executable Lean parser controls passed"
end FormalRV.QParamSpecSys.ParametricResourceSpecTests
