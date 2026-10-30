import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareSourceLayoutValue

/-!
# Source workspace expressions and their values

This module states the source-owned workspace expressions and their numeric values, as ordinary
expression-evaluator lemmas independent of any quantum cell channel: the define table `definitions`, the
widths `registerWidth` and `windowWidth`, and the zone stride (`zoneStrideBody`, `zone_definitions`,
`zone_stride_value`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareSourceLayoutValue`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoareSourceLayoutValue

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail

abbrev definitions := ResourceProof.geDefs

def windowWidth : SExpr := .add (.var "wExp") (.var "wMul")
def zoneStrideBody : SExpr :=
  .add (.add (.mul (.lit 2) windowWidth)
      (.pow (.lit 2) (.app "halfLo" [windowWidth])))
    (.pow (.lit 2) (.app "halfHi" [windowWidth]))

/-- The zone stride's body is pinned to the source definition. -/
theorem zone_definitions :
    definitions.find? (fun p ↦ p.1 == "zoneStride") =
      some ("zoneStride", { params := ["wExp", "wMul"], body := zoneStrideBody }) := rfl

/-- The existing source zone stride evaluates with a constant fuel bound. -/
theorem zone_stride_value (F we wm : Nat) (c : Ctx) (E M : SExpr)
    (hE : SExpr.evalF definitions (F + 2) c E = (we : ℂ))
    (hM : SExpr.evalF definitions (F + 2) c M = (wm : ℂ)) :
    SExpr.evalF definitions (F + 3) c (.app "zoneStride" [E, M]) =
      ((2 * (we + wm) + 2 ^ ((we + wm) / 2) + 2 ^ ((we + wm) - (we + wm) / 2) : Nat) : ℂ) := by
  rw [ResourceProof.evalF_app2_unfold "zoneStride" "wExp" "wMul" _ zone_definitions
    (F + 2) c E M, hE, hM]
  let c1 : Ctx := { c with vars := ("wExp", (we : ℂ)) :: ("wMul", (wm : ℂ)) :: c.vars }
  have hw : c1.lookupVar "wExp" = (we : ℂ) := by simp [c1, Ctx.lookupVar]
  have hm : c1.lookupVar "wMul" = (wm : ℂ) := by simp [c1, Ctx.lookupVar]
  have hs (f : Nat) : SExpr.evalF definitions f c1 windowWidth = ((we + wm : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ we wm (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hm)
  have hl := ResourceProof.halfLo_value (F + 1) c1 windowWidth (we + wm) (hs (F + 1))
  have hh := ResourceProof.halfHi_value (F + 1) c1 windowWidth (we + wm) (hs (F + 1))
  change SExpr.evalF definitions (F + 2) c1 zoneStrideBody = _
  exact evalF_add_nat _ _ _ _ _ (2 * (we + wm) + 2 ^ ((we + wm) / 2))
    (2 ^ ((we + wm) - (we + wm) / 2))
    (evalF_add_nat _ _ _ _ _ (2 * (we + wm)) (2 ^ ((we + wm) / 2))
      (evalF_mul_nat _ _ _ _ _ 2 (we + wm) (evalF_lit_any _ _ _ _) (hs (F + 2)))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hl))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hh)

#verify_clean zone_definitions
#verify_clean zone_stride_value

end FormalRV.Audit.GidneyEkera2021.HoareSourceLayoutValue
