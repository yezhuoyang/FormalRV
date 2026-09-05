/-
  FormalRV.Examples.Grover.FuelPin —
  ⚠⚠ **`comReady = true` IS NOT A WITNESS THAT ELABORATION FINISHED — GROVER'S PIN IS THREE FUEL
  SHORT OF WHAT IT READS AS.**

  `FormalRV/QParamSpec/Grover.lean:618-622` pins readiness with `comReady` ("Measured, not argued —
  `comReady` first holds at 12").  It does; `isGround` first holds at **15**.

  ✅ **GROVER ITSELF IS SAFE** — `groverFuel = 32` and `groverElab 4 1 9 4 8` IS ground, and its
  `toBaseCom` is handed the real `groverEnv` rather than `[]`, so even a residual `GExpr` would
  evaluate correctly.  The PIN is what is three fuel short of what it reads as, not the lane.
  `grover_shipped_fuel_is_ground` is the discharge.

  ★ This finding was made while proving the Lookup lane and was written down there; it is about
  `20_Grover.prog`, so it lives beside `20_Grover.prog`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParam.Elab
import FormalRV.Examples.Grover.GadgetSpec
open FormalRV.QParamSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.FuelPin

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Examples.Grover.Spec

/-- ⚠ the gap, measured: `comReady` at 12, `isGround` only at 15. -/
theorem grover_comReady_is_not_ground :
    (elabAt groverGenv [] 12 (groverEnv 4 1 9 4 8) groverProg).comReady = true
      ∧ isGround (elabAt groverGenv [] 12 (groverEnv 4 1 9 4 8) groverProg) = false
      ∧ isGround (elabAt groverGenv [] 14 (groverEnv 4 1 9 4 8) groverProg) = false
      ∧ isGround (elabAt groverGenv [] 15 (groverEnv 4 1 9 4 8) groverProg) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ✅ and the SHIPPED fuel is above it. -/
theorem grover_shipped_fuel_is_ground : isGround (groverElab 4 1 9 4 8) = true := rfl

#print axioms grover_comReady_is_not_ground
#print axioms grover_shipped_fuel_is_ground

end FormalRV.Examples.Grover.FuelPin
