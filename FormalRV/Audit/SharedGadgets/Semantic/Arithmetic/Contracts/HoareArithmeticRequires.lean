import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareTableRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoarePreparationRequires

/-!
# Numeric conditions at the preparation/arithmetic boundary: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires`
that read no program: `block_index_lt`. Beverland2022, CainXu2026, GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires` keeps the rows that
read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParam.Ex1
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open HoareLoadedPreparation HoarePreparationRequires HoareSourceLayoutValue
open HoareLoadedPass HoareLoadedModExp

/-- These are the exact block indices used by every actual multiplication pass. -/
theorem block_index_lt (mults count m pass k : Nat) (hm : m < mults)
    (hp : pass < 2) (hk : k < count) : (2 * m + pass) * count + k < 2 * mults * count := by
  have hmp : 2 * m + pass + 1 ≤ 2 * mults := by omega
  have hb := Nat.mul_le_mul_right count hmp
  nlinarith

end FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires
