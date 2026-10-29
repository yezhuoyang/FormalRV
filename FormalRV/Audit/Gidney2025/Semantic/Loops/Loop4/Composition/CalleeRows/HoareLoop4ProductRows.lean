import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4ProductTailRows

/-!
# Parsed product and release rows at the fourth step's arguments

This module supplies the actual parsed product and release rows at the fourth step's call arguments:
`products` proves `ProductRows` and `releases` proves `ReleaseRows`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ProductRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareLoop4StepCells (Layout relW)
open HoareLoop4StepLowering (half rest relBase relLCmd relHCmd)
open HoareLoop4ProductConsume (values context context_values)
open HoareLoop4ProductTailRows (ProductRows ReleaseRows)

theorem products (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) : ProductRows F c v := by
  intro high
  have hh := HoareLeafContracts.powerProduct_block F (context c v high) (values v high)
    (context_values c v high hv)
  cases high <;> exact hh

theorem releases (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) : ReleaseRows F c v := by
  intro high
  have hh := HoarePowerProductRelease.block F (context c v high) (values v high)
    (context_values c v high hv)
  cases high
  · exact hh
  · change Block HoarePowerProductRelease.releaseReq TransplantedLeafSpecs.Row.gDefsHere
      (F + 2) (context c v true) (v "dim")
      (PPRelease.ppReleaseCom (v "dim") (rest v) (v "addrBase" + half v)
        (v "ppBase" + 2 ^ half v) (relBase v + relW v) PPRelease.lamCZ) at hh
    have he : relBase v + relW v = relBase v + 2 ^ half v - half v - 1 := by
      have hp := h.half_pow
      unfold relW
      omega
    rw [he] at hh
    exact hh

#verify_clean products
#verify_clean releases

end FormalRV.Audit.Gidney2025.HoareLoop4ProductRows
