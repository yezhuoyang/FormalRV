import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackPlacement

/-!
# Third-step numerical result

This module defines the third step's numerical result, independent of its source statement positions:
`HoareLoop3LookupArithmetic.operand` is the looked-up operand and `HoareLoop3Middle.result` the arithmetic
result.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025

open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

namespace HoareLoop3LookupArithmetic

noncomputable def operand (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  xorNN (v "ell" + 1) 0 (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3")
    (v "ell" + 1) (v "tOff") addr (2 ^ (2 * v "w3")))

end HoareLoop3LookupArithmetic

namespace HoareLoop3Middle

open HoareLoop3LookupArithmetic (operand)

noncomputable def result (v : String → Nat) (aenv : ArrEnv) (a b : Nat) : Nat :=
  HoareModAddBackChain.result (v "ell") (v "modulus")
    ((operand v aenv a + b) % 2 ^ (v "ell" + 1))

end HoareLoop3Middle

end FormalRV.Audit.Gidney2025
