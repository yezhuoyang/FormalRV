import FormalRV.QParam.Elab
import FormalRV.Examples.Grover.GadgetSpec

/-!
# Grover elaboration fuel: `comReady` versus `isGround`

This module shows that `comReady = true` does not witness that elaboration of the Grover program has
finished: at the point `groverEnv 4 1 9 4 8`, `grover_comReady_is_not_ground` proves that `comReady`
already holds at fuel 12 while `isGround` first holds at fuel 15. `grover_shipped_fuel_is_ground`
proves that the program's own elaboration `groverElab 4 1 9 4 8`, at `groverFuel = 32`, is ground.
-/

open FormalRV.QParamSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.FuelPin

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Examples.Grover.Spec

/-- the gap, measured: `comReady` at 12, `isGround` only at 15. -/
theorem grover_comReady_is_not_ground :
    (elabAt groverGenv [] 12 (groverEnv 4 1 9 4 8) groverProg).comReady = true
      ∧ isGround (elabAt groverGenv [] 12 (groverEnv 4 1 9 4 8) groverProg) = false
      ∧ isGround (elabAt groverGenv [] 14 (groverEnv 4 1 9 4 8) groverProg) = false
      ∧ isGround (elabAt groverGenv [] 15 (groverEnv 4 1 9 4 8) groverProg) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ✅ and the shipped fuel is above it. -/
theorem grover_shipped_fuel_is_ground : isGround (groverElab 4 1 9 4 8) = true := rfl

#print axioms grover_comReady_is_not_ground
#print axioms grover_shipped_fuel_is_ground

end FormalRV.Examples.Grover.FuelPin
