import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareTableRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoarePreparationRequires

/-!
# Numeric conditions at the preparation/arithmetic boundary: the part that reads no program

The declarations of
`FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires` that read no
program: `block_index_lt`. Beverland2022, CainXu2026, GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires` keeps the
rows that read `GE2021.prog`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareArithmeticRequires

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParam.Ex1
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.Audit.SharedGadgets.HoareLoadedPreparation
  FormalRV.Audit.SharedGadgets.HoarePreparationRequires
  FormalRV.Audit.SharedGadgets.HoareSourceLayoutValue
open FormalRV.Audit.SharedGadgets.HoareLoadedPass FormalRV.Audit.SharedGadgets.HoareLoadedModExp

/-- These are the exact block indices used by every actual multiplication pass. -/
theorem block_index_lt (mults count m pass k : Nat) (hm : m < mults)
    (hp : pass < 2) (hk : k < count) : (2 * m + pass) * count + k < 2 * mults * count := by
  have hmp : 2 * m + pass + 1 ≤ 2 * mults := by omega
  have hb := Nat.mul_le_mul_right count hmp
  nlinarith

end FormalRV.Audit.SharedGadgets.HoareArithmeticRequires
