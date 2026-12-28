import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct

/-!
# `ppSpec` in GE2021's parse

This module ties the shared model of `powerProduct`
(`SharedGadgets/Semantic/Arithmetic/PhaseProducts/PowerProduct`) to `GE2021.prog`: the parsed
`ppSpec` define is `ppSpecBody` (`ge_ppSpec_lookup`) and evaluates to the model
(`ge_ppFactor_value`, `ge_ppSpec_value`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ### §6b The value chain — `ppSpec` evaluates to `ppProd`

The `rfl` pin below is the artifact's own `define`; the two theorems after it are the shared
`ppFactor_value` and `ppSpec_value` at GE2021's define table. -/

/-- The pin.  If `GE2021.prog` re-spells `ppSpec`, this breaks before any row does. -/
theorem ge_ppSpec_lookup : geDefs.find? (fun p => p.1 == "ppSpec")
    = some ("ppSpec", { params := ["k", "a", "S"], body := ppSpecBody }) := rfl

/-- one factor of the `Π`, evaluated. -/
theorem ge_ppFactor_value (F : Nat) (c : Ctx) (a S j : Nat)
    (ha : SExpr.evalF geDefs F c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs F c (SExpr.var "S") = (S : ℂ))
    (hj : SExpr.evalF geDefs F c (SExpr.var "j") = (j : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (((SExpr.lit 1).sub (SExpr.app "bit" [.var "S", .var "j"])).add
          ((SExpr.app "bit" [.var "S", .var "j"]).mul (SExpr.app "bit" [.var "a", .var "j"])))
      = ((ppFactor a S j : Nat) : ℂ) :=
  ppFactor_value geDefs ge_bit_lookup F c a S j ha hS hj

/-- `ppSpec(k, a, S)` is `ppProd a S k`. The factor `1 − bit` is subtracted in ℂ on one side and in
ℕ on the other, and the two agree because `bitN ≤ 1`. -/
theorem ge_ppSpec_value (F : Nat) (c : Ctx) (k a S : Nat)
    (hk : SExpr.evalF geDefs (F + 1) c (SExpr.var "k") = (k : ℂ))
    (ha : SExpr.evalF geDefs (F + 1) c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs (F + 1) c (SExpr.var "S") = (S : ℂ)) :
    SExpr.evalF geDefs (F + 2) c
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
      = ((ppProd a S k : Nat) : ℂ) :=
  ppSpec_value geDefs ge_bit_lookup ge_ppSpec_lookup F c _ _ _ k a S hk ha hS

end FormalRV.Audit.GidneyEkera2021.SemanticProof
