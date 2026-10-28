import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareL3PairSpec
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Values
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables

/-!
# lookup3aInvVal at the l3Defs table

This module evaluates the coherent pair's `lookup3aInvVal` define at the `l3Defs` table
(`lookup3aInv_app_value`: the window term times `c⁻¹ = (g^(p-2))^e mod p`), and transports the loop-3 value
defines it shares with the production table (`pAt`, `gpAt`, `powMod`, `modInv`, `lookup3aVal`) to it
(`evalF_nt`). The prime and generator are the context's tables `Pmod[i]`, `Gpr[i]` (`T.At c`); `1 < p` is the
caller's (`2 ≤ pAt(i)` in the rows' `requires`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open HoareDlogTables (Tables)

def ntNames : List String := ["lookup3aVal", "pAt", "gpAt", "powMod", "modInv"]

theorem nt_agree : DefAgreeOn gDefs l3Defs ntNames := by
  intro nm hnm
  simp only [ntNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nt_closed : DefClosedOn gDefs ntNames := by
  intro nm hnm d hd
  simp only [ntNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;>
    (conv at hd => lhs; whnf) <;> cases hd <;> simp [SExpr.appsOf, ntNames]

/-- An expression calling only these names evaluates alike at the two tables. -/
theorem evalF_nt (fl : Nat) (c : Ctx) (e : SExpr) (he : ∀ x ∈ SExpr.appsOf e, x ∈ ntNames) :
    SExpr.evalF l3Defs fl c e = SExpr.evalF gDefs fl c e :=
  (evalF_defEnv_congr gDefs l3Defs ntNames nt_agree nt_closed fl e he c).symm

theorem modInv_app_value (F : Nat) (c : Ctx) (A P : SExpr) (a p : Nat)
    (ha : SExpr.evalF gDefs (F + 1) c A = (a : ℂ))
    (hp : SExpr.evalF gDefs (F + 1) c P = (p : ℂ)) (hp1 : 1 < p) :
    SExpr.evalF gDefs (F + 2) c (.app "modInv" [A, P]) = ((a ^ (p - 2) % p : Nat) : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "modInv") =
      some ("modInv", ⟨["a", "p"], [],
        .app "powMod" [.var "a", .sub (.var "p") (.lit 2), .var "p"]⟩) := rfl
  rw [evalF_app_any gDefs (F + 1) c "modInv" "modInv" [A, P] _ hd]
  simp only [List.map_cons, List.map_nil, ha, hp]
  let cc : Ctx := { c with vars := [("a", (a : ℂ)), ("p", (p : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 1) cc _ = _
  have va : SExpr.evalF gDefs F cc (.var "a") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp : SExpr.evalF gDefs F cc (.var "p") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  exact powMod_app_value F cc _ _ _ a (p - 2) p va
    (valN_sub _ _ _ _ _ _ _ vp (evalF_lit_any _ _ _ 2) (by omega)) vp hp1

/-- The parsed `lookup3aInvVal` definition. -/
theorem inv_lookup : l3Defs.find? (fun q ↦ q.1 == "lookup3aInvVal") =
    some ("lookup3aInvVal", ⟨["wW", "i", "j", "k", "addr"], [],
      .mod (.mul (.mod (.mul (.mod (.var "addr") (.pow (.lit 2) (.var "wW")))
        (.pow (.lit 2) (.mul (.var "k") (.var "wW")))) (.app "pAt" [.var "i"]))
        (.app "powMod" [.app "modInv" [.app "gpAt" [.var "i"], .app "pAt" [.var "i"]],
          .mul (.shr (.var "addr") (.var "wW"))
            (.pow (.lit 2) (.mul (.var "j") (.var "wW"))),
          .app "pAt" [.var "i"]])) (.app "pAt" [.var "i"])⟩) := rfl

/-- `lookup3aInvVal` at the `l3Defs` table: the window term times `c⁻¹ = (g^(p-2))^e mod p`. -/
theorem lookup3aInv_app_value (F : Nat) (c : Ctx) (W I J K A : SExpr) (w i j k a : Nat)
    (hw : SExpr.evalF l3Defs (F + 5) c W = (w : ℂ))
    (hi : SExpr.evalF l3Defs (F + 5) c I = (i : ℂ))
    (hj : SExpr.evalF l3Defs (F + 5) c J = (j : ℂ))
    (hk : SExpr.evalF l3Defs (F + 5) c K = (k : ℂ))
    (ha : SExpr.evalF l3Defs (F + 5) c A = (a : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) :
    SExpr.evalF l3Defs (F + 6) c (.app "lookup3aInvVal" [W, I, J, K, A]) =
      (((a % 2 ^ w * 2 ^ (k * w)) % T.pr i *
        (((T.gr i) ^ (T.pr i - 2) % T.pr i) ^ ((a / 2 ^ w) * 2 ^ (j * w)) % T.pr i)) %
          T.pr i : Nat) := by
  rw [evalF_app_any l3Defs (F + 5) c "lookup3aInvVal" "lookup3aInvVal" [W, I, J, K, A] _
    inv_lookup]
  simp only [List.map_cons, List.map_nil, hw, hi, hj, hk, ha]
  let cc : Ctx := { c with vars := [("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("k", (k : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF l3Defs (F + 5) cc _ = _
  rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames])]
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
  have hp := hp1
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "pAt" [.var "i"]) =
      ((T.pr i : Nat) : ℂ) := pAt_app_value f cc (.var "i") i (vi _) T.pr hT.1
  have vg (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "gpAt" [.var "i"]) =
      ((T.gr i : Nat) : ℂ) := gpAt_app_value f cc (.var "i") i (vi _) T.gr hT.2.1
  have vtw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.var "wW") 2 w
    (evalF_lit_any _ _ _ _) (vw f)
  have vkw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "k") (.var "wW"))
    2 (k * w) (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (vk f) (vw f))
  have vjw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "j") (.var "wW"))
    2 (j * w) (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (vj f) (vw f))
  have vinv := modInv_app_value (F + 2) cc _ _ (T.gr i) (T.pr i) (vg (F + 1)) (vp (F + 1)) hp
  have vsh : SExpr.evalF gDefs (F + 4) cc (.shr (.var "addr") (.var "wW")) =
      ((a / 2 ^ w : Nat) : ℂ) := by
    exact valN_shr gDefs (F + 4) cc _ _ _ _ (va _) (vw _)
  have vpow := powMod_app_value (F + 4) cc _ _ _ ((T.gr i) ^ (T.pr i - 2) % T.pr i)
    ((a / 2 ^ w) * 2 ^ (j * w)) (T.pr i) vinv
    (evalF_mul_nat _ _ _ _ _ _ _ vsh (vjw _)) (vp (F + 2)) hp
  exact valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (va _) (vtw _) (Nat.two_pow_pos _))
      (vkw _)) (vp (F + 3)) (by omega)) vpow) (vp (F + 3)) (by omega)

#verify_clean nt_agree
#verify_clean nt_closed
#verify_clean modInv_app_value
#verify_clean lookup3aInv_app_value

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
