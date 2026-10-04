import FormalRV.QParamSpecSys.Parametric.UniformCallSpecifications
import FormalRV.Verifier.ProofSharing

namespace FormalRV.QParamSpecSys.UniformCallSpecificationsTests
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open UniformCallSpecifications
set_option autoImplicit false

def fields : List (String × IdxExpr) :=
  [("cell_runtime_ns_max", .mul (.var "n") (.lit 40))]

def leaf : SysOp :=
  {kind := .pauliFrameUpdate, qubits := [Site.dataAt (.var "i")],
   startAt := ⟨.lit 0, .ns⟩}

def cell : SysGadget :=
  {name := "cell", formals := ["n"], span := ⟨.mul (.var "n") (.lit 40), .ns⟩,
   body := .forRange "i" (.lit 0) (.var "n") ⟨.lit 40, .ns⟩
     (.op leaf)}

def call (n : IdxExpr) : SysProg := .call "cell" [n] ⟨.lit 0, .ns⟩

theorem changed_local_rejected :
    check [cell] [("n", 3)] fields 2 [] (call (.lit 2)) = false := by decide +kernel

theorem inherited_value_accepted :
    check [cell] [("n", 3)] fields 2 [] (call (.var "n")) = true := by decide +kernel

theorem nested_mismatch_rejected :
    check [{cell with name := "outer", body := call (.lit 2)}, cell] [("n", 3)] fields 3 []
      (.call "outer" [.var "n"] ⟨.lit 0, .ns⟩) = false := by decide +kernel

/-- No trip enumeration is needed even when the call-free leaf loop is enormous. -/
theorem unbounded (n : Nat) :
    Uniform [cell] [("n", n)] fields [] (call (.var "n")) := by
  apply sound (fuel := 2)
  simp [check, hasCalls, cell, call, ParametricCallAssembly.callFields,
    ParametricCallAssembly.namedExpressions, fields, ParametricResourceSpec.evaluate,
    SourceCompletion.arguments, envOf, nexpr_eval]

theorem large : Uniform [cell] [("n", 1000000000000000000)] fields []
    (call (.var "n")) := unbounded _

#verify_clean changed_local_rejected
#verify_clean inherited_value_accepted
#verify_clean nested_mismatch_rejected
#verify_clean unbounded
#verify_clean large
#verify_shared large via unbounded within 12
end FormalRV.QParamSpecSys.UniformCallSpecificationsTests
