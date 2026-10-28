import FormalRV.QEC.LPCssCondition
import FormalRV.QEC.Instances

/-!
# Well-shapedness of the lifted-product codes lp16, lp20 and lp24

This module instantiates the parametric `liftedProduct_well_shaped` of `LPCssCondition` at the paper
codes `lp16`, `lp20` and `lp24` (`lp16_well_shaped`, `lp20_well_shaped`, `lp24_well_shaped`,
combined in `lp_codes_well_shaped`). The only `decide`s are on the shape of the 3×7 seed, not on the
check matrices of 2610 to 5278 columns, so this gives the `well_shaped` half of `code.valid` for
these codes without `native_decide`. The `css_condition` half is not proved here.
-/

namespace FormalRV.QEC.LPInstancesValid

open FormalRV.QEC.Algebraic
open FormalRV.QEC.Instances
open FormalRV.QEC

/-- **`lp16` ([[2610,744,16]]) is well-shaped — native-free.**  From the parametric
    `liftedProduct_well_shaped`; the only `decide`s are on the 3×7 seed `A_lp16`'s shape
    (`length = 3`, rows `length = 7`), NOT the 2610-column check matrices. -/
theorem lp16_well_shaped : lp16.well_shaped = true :=
  liftedProduct_well_shaped 45 A_lp16 3 7 (by decide) (by decide)

/-- **`lp20` ([[4350,1224,20]]) is well-shaped — native-free.** -/
theorem lp20_well_shaped : lp20.well_shaped = true :=
  liftedProduct_well_shaped 75 A_lp20 3 7 (by decide) (by decide)

/-- **`lp24` ([[5278,1480,24]]) is well-shaped — native-free.** -/
theorem lp24_well_shaped : lp24.well_shaped = true :=
  liftedProduct_well_shaped 91 A_lp24 3 7 (by decide) (by decide)

/-- The well_shaped half of `code.valid` holds for all three real LP memory codes, with no
    `decide`/`native_decide` at the 2600–5300-column scale. -/
theorem lp_codes_well_shaped :
    lp16.well_shaped = true ∧ lp20.well_shaped = true ∧ lp24.well_shaped = true :=
  ⟨lp16_well_shaped, lp20_well_shaped, lp24_well_shaped⟩

end FormalRV.QEC.LPInstancesValid
