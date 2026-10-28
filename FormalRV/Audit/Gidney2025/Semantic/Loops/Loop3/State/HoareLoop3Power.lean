import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Outer

/-!
# Modular power computed by pyLoop3

The canonical `pyLoop3` definition computes the modular power consumed by the prime-loop contract. Its window
counts and evaluator depth remain explicit. `pyLoop3_app_value` interprets the wrapper around the checked
outer and inner recurrences, and `pyLoop3_full_power` shows that all exponent bits are covered under the range
declared by `gLoop3`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Power
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoarePrimeArithmetic HoareLoop3Values HoareLoop3Outer
open HoareDlogTables (Tables)

/-- Interpret the actual wrapper around the checked outer and inner recurrences. -/
theorem pyLoop3_app_value (F : Nat) (c : Ctx) (W A B I X : SExpr) (w wa wb i x : Nat)
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i)
    (hw : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c W = (w : ℂ))
    (ha : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c A = (wa : ℂ))
    (hb : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c B = (wb : ℂ))
    (hi : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c I = (i : ℂ))
    (hx : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c X = (x : ℂ))
    (hwa : 2 ≤ wa) (hcap : T.pr i ≤ 2 ^ (wb * w)) :
    SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 10) c (.app "pyLoop3" [W, A, B, I, X]) =
      (((T.gr i) ^ (x % 2 ^ (wa * w)) % T.pr i : Nat) : ℂ) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "pyLoop3") =
      some ("pyLoop3", ⟨["wW", "WA", "WB", "i", "dlog"], [], .app "l3Outer"
        [.sub (.var "WA") (.lit 2), .var "wW", .var "WB", .var "i", .var "dlog",
          .app "lookup3cVal" [.var "i", .mod (.var "dlog")
            (.pow (.lit 2) (.mul (.lit 2) (.var "wW")))]]⟩) := rfl
  rw [evalF_app_any gDefs (F + 2 * (wa - 2) + wb + 9) c "pyLoop3" "pyLoop3" _ _ hd]
  simp only [List.map_cons, List.map_nil, hw, ha, hb, hi, hx]
  let cc : Ctx := { c with vars := [("wW", (w : ℂ)), ("WA", (wa : ℂ)),
    ("WB", (wb : ℂ)), ("i", (i : ℂ)), ("dlog", (x : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) cc _ = _
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "WA") = (wa : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vb (f : Nat) : SExpr.evalF gDefs f cc (.var "WB") = (wb : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vx (f : Nat) : SExpr.evalF gDefs f cc (.var "dlog") = (x : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vlo (f : Nat) : SExpr.evalF gDefs f cc
      (.mod (.var "dlog") (.pow (.lit 2) (.mul (.lit 2) (.var "wW")))) =
      ((x % 2 ^ (2 * w) : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ _ (vx f)
      (valN_pow _ _ _ _ _ 2 (2 * w) (evalF_lit_any _ _ _ _)
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vw f))) (Nat.two_pow_pos _)
  have hinit := lookup3c_app_value (F + 2 * (wa - 2) + wb + 4) cc _ _ i
    (x % 2 ^ (2 * w)) (vi _) (vlo _) T hT hp1
  have hout := outer_app_value (wa - 2) (F + 3) cc
    (.sub (.var "WA") (.lit 2)) (.var "wW") (.var "WB") (.var "i") (.var "dlog")
    (.app "lookup3cVal" [.var "i", .mod (.var "dlog")
      (.pow (.lit 2) (.mul (.lit 2) (.var "wW")))]) w wb i x T hT hp1
    (valN_sub _ _ _ _ _ wa 2 (va _) (evalF_lit_any _ _ _ _) hwa)
    (vw _) (vb _) (vi _) (vx _) (by
      rw [show F + 3 + 2 * (wa - 2) + wb + 5 = F + 2 * (wa - 2) + wb + 8 by omega]
      exact hinit) hcap
  rw [Nat.sub_add_cancel hwa] at hout
  rw [show F + 3 + 2 * (wa - 2) + wb + 6 = F + 2 * (wa - 2) + wb + 9 by omega] at hout
  exact hout

/-- All exponent bits are covered under the range declared by `gLoop3`. -/
theorem pyLoop3_full_power (F : Nat) (c : Ctx) (W A B I X : SExpr) (w wa wb i x : Nat)
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i)
    (hw : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c W = (w : ℂ))
    (ha : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c A = (wa : ℂ))
    (hb : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c B = (wb : ℂ))
    (hi : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c I = (i : ℂ))
    (hx : SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 9) c X = (x : ℂ))
    (hwa : 2 ≤ wa) (hcap : T.pr i ≤ 2 ^ (wb * w)) (hxw : x < 2 ^ (wa * w)) :
    SExpr.evalF gDefs (F + 2 * (wa - 2) + wb + 10) c (.app "pyLoop3" [W, A, B, I, X]) =
      (((T.gr i) ^ x % T.pr i : Nat) : ℂ) := by
  rw [pyLoop3_app_value F c W A B I X w wa wb i x T hT hp1 hw ha hb hi hx hwa hcap,
    Nat.mod_eq_of_lt hxw]

#verify_clean pyLoop3_app_value
#verify_clean pyLoop3_full_power
end FormalRV.Audit.Gidney2025.HoareLoop3Power
