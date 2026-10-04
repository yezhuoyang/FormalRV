import FormalRV.Compile.Lowering.Resources.SymbolicBoundWalk

namespace FormalRV.Compile.SymbolicBoundControls

open FormalRV.QEC.Parametric (IdxExpr)
open SymbolicBoundWalk

theorem zero_denominator_envelope :
    boundOver "i" (.lit 0) (.var "n") (.div (.lit 1) (.var "i")) = some (.lit 1) := by
  decide +kernel

/-- A bounded remainder is valid even when its dividend has unsupported variable growth. -/
theorem positive_modulus_envelope :
    boundOver "i" (.lit 0) (.var "n")
      (.mod (.pow (.var "i") (.var "i")) (.lit 2)) = some (.lit 1) := by
  decide +kernel

theorem captured_endpoint_refused :
    boundOver "i" (.lit 0) (.add (.var "i") (.lit 1)) (.var "i") = none := by
  decide +kernel

theorem variable_power_refused :
    boundOver "i" (.lit 0) (.var "n") (.pow (.var "i") (.var "i")) = none := by
  decide +kernel

theorem zero_base_variable_power_refused :
    boundOver "i" (.lit 0) (.var "n") (.pow (.lit 0) (.var "i")) = none := by
  decide +kernel

theorem symbolic_modulus_accepts :
    (boundOver "i" (.lit 0) (.var "n") (.mod (.var "i") (.var "m"))).isSome = true := by
  decide +kernel

/-- Array bounds use the whole finite prefix, including entries away from either endpoint. -/
theorem table_prefix_envelope :
    boundOver "i" (.lit 0) (.lit 3) (.arr "table" (.var "i")) =
      some (.tableMax "table" (.lit 3)) := by decide +kernel

#verify_clean zero_denominator_envelope
#verify_clean positive_modulus_envelope
#verify_clean captured_endpoint_refused
#verify_clean variable_power_refused
#verify_clean zero_base_variable_power_refused
#verify_clean symbolic_modulus_accepts
#verify_clean table_prefix_envelope

end FormalRV.Compile.SymbolicBoundControls
