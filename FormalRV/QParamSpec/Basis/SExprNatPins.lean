import FormalRV.QParamSpec.Basis.SExprNat
import FormalRV.Verifier.ProofGate

/-!
# Checks for the `sexpr_nat` tactic

This module checks `sexpr_nat` on expression shapes that occur in the paper audits, ending with the
`toffL3` body (`toffL3Body`), whose value `toffL3_body_value` is evaluated in one tactic call.
-/

namespace FormalRV.QParamSpec.BasisRail.SExprNatPins

open FormalRV.QParamSpec.QParamSpec

example (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)) :
    SExpr.evalF de F c (.add (.mul (.lit 2) (.var "w3")) (.lit 1)) =
    ((2 * v "w3" + 1 : ℕ) : ℂ) := by
  sexpr_nat

-- the stated value may be any spelling of the same natural
example (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)) :
    SExpr.evalF de F c (.add (.mul (.lit 2) (.var "w3")) (.lit 1)) =
    ((1 + v "w3" * 2 : ℕ) : ℂ) := by
  sexpr_nat

-- a variable bound by its own hypothesis
example (de : DefEnv) (F : Nat) (c : Ctx) (w3 : Nat)
    (hw : c.lookupVar "wW" = ((w3 : ℕ) : ℂ)) :
    SExpr.evalF de F c (.pow (.lit 2) (.mul (.lit 2) (.var "wW"))) = ((2 ^ (2 * w3) : ℕ) : ℂ) := by
  sexpr_nat

-- monus: the side condition is discharged from the context
example (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)) (hWa : 2 ≤ v "W3a") :
    SExpr.evalF de F c (.sub (.var "W3a") (.lit 2)) = ((v "W3a" - 2 : ℕ) : ℂ) := by
  sexpr_nat

-- monus under a power: the side condition needs `2·w < 2^(2·w)`, which `nexpr_prep` supplies
example (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)) :
    SExpr.evalF de F c (.sub
    (.sub (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))) (.mul (.lit 2) (.var "w3"))) (.lit 1))
      = ((2 ^ (2 * v "w3") - 2 * v "w3" - 1 : ℕ) : ℂ) := by
  sexpr_nat

-- remainder and floor division
example (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)) (hp : 0 < v "p") :
    SExpr.evalF de F c (.add (.mod (.var "a") (.var "p")) (.fdiv (.var "a") (.lit 2)))
      = ((v "a" % v "p" + v "a" / 2 : ℕ) : ℂ) := by
  sexpr_nat

/-! ### Twin 4 — the `toffL3` body
`toffL3_app_value`, `measL3_app_value` in
`FormalRV/Audit/Gidney2025/Resource/Logical/Gadgets/OnePrime/SpecLemmas.lean` evaluates
`define toffL3(wW, WA, WB, ellW)` at a context that binds the four formals, by a hand-built tree of
`evalF_add_nat`/`evalF_mul_nat`/`evalF_sub_nat` calls with every intermediate ℕ value spelled out.
Once the body is a literal, this is the whole proof. -/
def toffL3Body : SExpr :=
  .add (.sub (.sub (.pow (.lit 2) (.mul (.lit 2) (.var "wW"))) (.mul (.lit 2) (.var "wW")))
    (.lit 1)) (.mul (.mul (.sub (.var "WA") (.lit 2)) (.var "WB"))
      (.add (.sub (.sub (.pow (.lit 2) (.mul (.lit 2) (.var "wW"))) (.mul (.lit 2) (.var "wW")))
      (.lit 1)) (.mul (.lit 2) (.var "ellW"))))

theorem toffL3_body_value (de : DefEnv) (F : Nat) (c1 : Ctx) (w3 W3a W3b e : Nat)
    (hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ)) (hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ))
    (hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ)) (hell : c1.lookupVar "ellW" = ((e + 1 : ℕ) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF de F c1 toffL3Body
      = ((2 ^ (2 * w3) - 2 * w3 - 1
          + (W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)) : ℕ) : ℂ) := by
  unfold toffL3Body
  sexpr_nat

#verify_clean toffL3_body_value

end FormalRV.QParamSpec.BasisRail.SExprNatPins
