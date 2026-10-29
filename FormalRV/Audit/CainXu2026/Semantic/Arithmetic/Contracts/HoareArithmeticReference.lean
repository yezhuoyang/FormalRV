import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpOutput
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateAction
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Audit.CainXu2026.Semantic.Preparation.HoarePreparationModExp
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareStraddledModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue

/-!
# Cain–Xu arithmetic reference on the prepared state

This module defines the arithmetic reference of the Cain–Xu modexp loop on the prepared state:
`arithmeticFamily` is the loop's action on one prepared label and `arithmeticVector` the resulting state.
The loop reads the `nA + ehL` Hadamarded exponent bits through `numMults` straddling windows (the last
partial window reads declared zero wires) and acts on both coset registers. No implementation contract or
final probability bound is assumed.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareArithmeticReference
open scoped BigOperators Classical
open FormalRV.Framework Matrix
open HoarePreparationModExp

/-- the loop's action on one prepared label -/
def arithmeticFamily (v : String → Nat) (T : Nat → Nat) (a : ExpIndex v) : Nat → Bool :=
  HoareStraddledModExp.actualFamilyF (v "bits") (v "cm") (v "N") (v "wExp") (v "wMul")
    (v "numWinMul") (v "tSize") (v "pBase") (v "wBase") (v "expWire") (v "nA" + v "ehL")
    (v "numMults") T (update (fun _ ↦ false) (v "ctrlWire") true) a

/-- the loop's output vector on the prepared superposition -/
noncomputable def arithmeticVector (v : String → Nat) (T : Nat → Nat) :=
  ∑ a : ExpIndex v, preparationAmplitude v a • f_to_vec (v "dim") (arithmeticFamily v T a)

end FormalRV.Audit.CainXu2026.HoareArithmeticReference
