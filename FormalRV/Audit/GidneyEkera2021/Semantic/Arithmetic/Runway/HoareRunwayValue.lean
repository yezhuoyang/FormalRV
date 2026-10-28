import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddContract
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.RelocAdder
import FormalRV.QParamSpec.Basis.Arithmetic.RunwayAddBasis

/-!
# The value of `pieceCount` in the GE2021 define table

This module proves `piece_count_value`: in the GE2021 define table `definitions`, the source-authored
`pieceCount(bits, gSep)` evaluates to the ceiling division `(b + g - 1) / g`. It is an arithmetic bridge
for the packed runway addition, not a lookup channel.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.GidneyEkera2021.HoareRunwayValue

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisRunwayAdd
open FormalRV.Audit.GidneyEkera2021.HoareLookupAddContract

theorem piece_count_value (fuel b g : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = (b : ℂ)) (hg : c.lookupVar "gSep" = (g : ℂ))
    (hbg : 1 ≤ b + g) :
    SExpr.evalF definitions (fuel + 2) c (.app "pieceCount" [.var "bits", .var "gSep"]) =
      (((b + g - 1) / g : Nat) : ℂ) := by
  have hpc : definitions.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", {
        params := ["bits", "gSep"]
        body := .app "ceilDiv" [.var "bits", .var "gSep"] }) := rfl
  have hcd : definitions.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", {
        params := ["x", "y"]
        body := .fdiv (.sub (.add (.var "x") (.var "y")) (.lit 1)) (.var "y") }) := rfl
  rw [evalF_app_any definitions (fuel + 1) c _ _ _ _ hpc]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, evalF_var_any, hb, hg]
  rw [evalF_app_any definitions fuel _ _ _ _ _ hcd]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, evalF_var_any]
  simp only [Ctx.lookupVar, List.find?_cons, beq_self_eq_true,
    Option.map_some, Option.getD_some]
  apply evalF_fdiv_nat
  · apply evalF_sub_nat _ _ _ _ _ (b + g) 1 hbg
    · apply evalF_add_nat
      · simp [evalF_var_any, Ctx.lookupVar]
      · simp [evalF_var_any, Ctx.lookupVar]
    · exact evalF_lit_any _ _ _ _
  · simp [evalF_var_any, Ctx.lookupVar]

#verify_clean piece_count_value

end FormalRV.Audit.GidneyEkera2021.HoareRunwayValue
