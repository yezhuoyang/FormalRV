import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables

/-!
# Exponentiation-loop lookup definitions of the third loop

This module interprets the exponentiation loop's actual lookup definitions. All modular powering and
expression evaluation reuse the established source bridges. The prime and generator are the context's tables
`Pmod[i]`, `Gpr[i]` (`T.At c`); the prime's `1 < p` is the caller's (`2 <= modulus`, `modulus = pAt(i)` in the
rows' `requires`). `window_succ`, `lookup3c_app_value` and `lookup3a_app_value` evaluate the lookup defines.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Values
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic
open HoareDlogTables (Tables)

theorem window_succ (x w k : Nat) :
    x % 2 ^ ((k + 1) * w) = x % 2 ^ (k * w) +
      (x / 2 ^ (k * w) % 2 ^ w) * 2 ^ (k * w) := by
  rw [Nat.add_mul, Nat.one_mul, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (k * w))]

theorem lookup3c_app_value (F : Nat) (c : Ctx) (I A : SExpr) (i a : Nat)
    (hi : SExpr.evalF gDefs (F + 3) c I = (i : ℂ))
    (ha : SExpr.evalF gDefs (F + 3) c A = (a : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) :
    SExpr.evalF gDefs (F + 4) c (.app "lookup3cVal" [I, A]) =
      (((T.gr i) ^ a % T.pr i : Nat) : ℂ) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "lookup3cVal") =
      some ("lookup3cVal", ⟨["i", "addr"], [], .app "powMod"
        [.app "gpAt" [.var "i"], .var "addr", .app "pAt" [.var "i"]]⟩) := rfl
  rw [evalF_app_any gDefs (F + 3) c "lookup3cVal" "lookup3cVal" [I, A] _ hd]
  simp only [List.map_cons, List.map_nil, hi, ha]
  let cc : Ctx := { c with vars := [("i", (i : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 3) cc _ = _
  have vi : SExpr.evalF gDefs (F + 1) cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  exact powMod_app_value (F + 2) cc _ _ _ (T.gr i) a (T.pr i)
    (gpAt_app_value F cc _ i vi T.gr hT.2.1)
    (by simp [cc, evalF_var_any, Ctx.lookupVar])
    (pAt_app_value F cc _ i vi T.pr hT.1) hp1

theorem lookup3a_app_value (F : Nat) (c : Ctx) (W I J K A : SExpr) (w i j k a : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 3) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 3) c J = (j : ℂ))
    (hk : SExpr.evalF gDefs (F + 3) c K = (k : ℂ))
    (ha : SExpr.evalF gDefs (F + 3) c A = (a : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) :
    SExpr.evalF gDefs (F + 4) c (.app "lookup3aVal" [W, I, J, K, A]) =
      (((a % 2 ^ w * 2 ^ (k * w)) % T.pr i *
        ((T.gr i) ^ ((a / 2 ^ w) * 2 ^ (j * w)) % T.pr i)) % T.pr i : Nat) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "lookup3aVal") =
      some ("lookup3aVal", ⟨["wW", "i", "j", "k", "addr"], [],
        .mod (.mul (.mod (.mul (.mod (.var "addr") (.pow (.lit 2) (.var "wW")))
          (.pow (.lit 2) (.mul (.var "k") (.var "wW")))) (.app "pAt" [.var "i"]))
          (.app "powMod" [.app "gpAt" [.var "i"],
            .mul (.shr (.var "addr") (.var "wW"))
              (.pow (.lit 2) (.mul (.var "j") (.var "wW"))),
            .app "pAt" [.var "i"]])) (.app "pAt" [.var "i"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 3) c "lookup3aVal" "lookup3aVal"
    [W, I, J, K, A] _ hd]
  simp only [List.map_cons, List.map_nil, hw, hi, hj, hk, ha]
  let cc : Ctx := { c with vars := [("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("k", (k : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 3) cc _ = _
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp := pAt_app_value (F + 1) cc (.var "i") i (vi _) T.pr hT.1
  have hp := hp1
  have vtw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.var "wW") 2 w
    (evalF_lit_any _ _ _ _) (vw f)
  have vkw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "k") (.var "wW"))
    2 (k * w) (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (vk f) (vw f))
  have vjw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "j") (.var "wW"))
    2 (j * w) (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (vj f) (vw f))
  have vl := valN_mod gDefs (F + 3) cc _ _ (a % 2 ^ w * 2 ^ (k * w)) (T.pr i)
    (evalF_mul_nat _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (va _) (vtw _) (Nat.two_pow_pos _)) (vkw _)) vp (by omega)
  have vr := powMod_app_value (F + 2) cc _ _ _ (T.gr i)
    ((a / 2 ^ w) * 2 ^ (j * w)) (T.pr i)
    (gpAt_app_value F cc (.var "i") i (vi _) T.gr hT.2.1)
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ (va _) (vw _)) (vjw _))
    (pAt_app_value F cc (.var "i") i (vi _) T.pr hT.1) hp
  exact valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vl vr) vp (by omega)

#verify_clean window_succ
#verify_clean lookup3c_app_value
#verify_clean lookup3a_app_value
end FormalRV.Audit.Gidney2025.HoareLoop3Values
