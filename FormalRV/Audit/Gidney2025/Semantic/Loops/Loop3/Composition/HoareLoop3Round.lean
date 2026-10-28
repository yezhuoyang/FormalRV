import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Values

/-!
# Inner exponentiation loop as multiplication modulo its prime

The parsed inner exponentiation loop is multiplication modulo its prime. The induction follows the source
recurrence and the processed residue windows: `round_lookup` reads the parsed recurrence, `round_arithmetic`
gives one window's arithmetic, and `round_app_value` shows that after `k` windows the recurrence has
multiplied the low `k*w` residue bits by the modular power named by the exponent window.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Round
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value evalF_iteCmp_any)
open HoarePrimeArithmetic HoareLoop3Values
open HoareDlogTables (Tables)

private def roundArgs (K W I J H R : SExpr) : List SExpr := [K, W, I, J, H, R]
private def previous : SExpr := .sub (.var "k") (.lit 1)
private def windowPower : SExpr := .pow (.lit 2) (.var "wW")
private def address : SExpr := .add (.mul (.var "lHi") windowPower)
  (.mod (.shr (.var "res") (.mul previous (.var "wW"))) windowPower)
private def recursiveArgs : List SExpr := roundArgs previous (.var "wW") (.var "i")
  (.var "j") (.var "lHi") (.var "res")

private theorem round_lookup : gDefs.find? (fun p ↦ p.1 == "l3Round") =
    some ("l3Round", ⟨["k", "wW", "i", "j", "lHi", "res"], [],
      .iteCmp .eq (.var "k") (.lit 0) (.lit 0)
        (.mod (.add (.app "l3Round" recursiveArgs)
          (.app "lookup3aVal" [.var "wW", .var "i", .var "j", previous, address]))
          (.app "pAt" [.var "i"]))⟩) := rfl

theorem round_arithmetic (r w k q p : Nat) :
    ((r % 2 ^ (k * w) * q) % p +
      ((r / 2 ^ (k * w) % 2 ^ w * 2 ^ (k * w)) % p * (q % p)) % p) % p =
      (r % 2 ^ ((k + 1) * w) * q) % p := by
  rw [← Nat.mul_mod, ← Nat.add_mod, ← Nat.add_mul, ← window_succ]

/-- After k windows the source recurrence has multiplied the low k*w residue
bits by the modular power named by this exponent window. -/
theorem round_app_value (k F : Nat) (c : Ctx) (K W I J H R : SExpr) (w i j h r : Nat)
    (hk : SExpr.evalF gDefs (F + k + 4) c K = (k : ℂ))
    (hw : SExpr.evalF gDefs (F + k + 4) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + k + 4) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + k + 4) c J = (j : ℂ))
    (hh : SExpr.evalF gDefs (F + k + 4) c H = (h : ℂ))
    (hr : SExpr.evalF gDefs (F + k + 4) c R = (r : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) :
    SExpr.evalF gDefs (F + k + 5) c (.app "l3Round" (roundArgs K W I J H R)) =
      (((r % 2 ^ (k * w)) * (T.gr i) ^ (h * 2 ^ (j * w))) % T.pr i : Nat) := by
  induction k generalizing F c K W I J H R with
  | zero =>
    rw [evalF_app_any gDefs (F + 0 + 4) c "l3Round" "l3Round" _ _ round_lookup]
    simp only [roundArgs, List.map_cons, List.map_nil, hk, hw, hi, hj, hh, hr]
    rw [evalF_iteCmp_any, evalF_var_any, evalF_lit_any]
    norm_num [Ctx.lookupVar, cmpHolds, evalF_lit_any]
    simp only [Nat.mod_one, Nat.zero_mul, Nat.zero_mod, Nat.cast_zero]
  | succ k ih =>
    rw [evalF_app_any gDefs (F + (k + 1) + 4) c "l3Round" "l3Round" _ _ round_lookup]
    simp only [roundArgs, List.map_cons, List.map_nil, hk, hw, hi, hj, hh, hr]
    let cc : Ctx := { c with vars := [("k", ((k + 1 : Nat) : ℂ)), ("wW", (w : ℂ)),
      ("i", (i : ℂ)), ("j", (j : ℂ)), ("lHi", (h : ℂ)), ("res", (r : ℂ))] ++ c.vars }
    change SExpr.evalF gDefs (F + k + 5) cc _ = _
    have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = ((k + 1 : Nat) : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vh (f : Nat) : SExpr.evalF gDefs f cc (.var "lHi") = (h : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vr (f : Nat) : SExpr.evalF gDefs f cc (.var "res") = (r : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vprev (f : Nat) : SExpr.evalF gDefs f cc previous = (k : ℂ) := by
      simpa only [Nat.add_sub_cancel] using
        valN_sub gDefs f cc _ _ (k + 1) 1 (vk f) (evalF_lit_any _ _ _ _) (by omega)
    rw [evalF_iteCmp_any, vk, evalF_lit_any]
    have hcond : cmpHolds .eq ((k + 1 : Nat) : ℂ) (0 : ℂ) = false := by
      simp only [cmpHolds, decide_eq_false_iff_not]
      exact_mod_cast Nat.succ_ne_zero k
    simp only [Nat.cast_zero, hcond, Bool.false_eq_true, ↓reduceIte]
    have vpower (f : Nat) : SExpr.evalF gDefs f cc windowPower = ((2 ^ w : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) (vw f)
    let d := r / 2 ^ (k * w) % 2 ^ w
    have vd (f : Nat) : SExpr.evalF gDefs f cc
        (.mod (.shr (.var "res") (.mul previous (.var "wW"))) windowPower) = (d : ℂ) :=
      valN_mod _ _ _ _ _ _ _
        (valN_shr _ _ _ _ _ _ _ (vr f) (evalF_mul_nat _ _ _ _ _ _ _ (vprev f) (vw f)))
        (vpower f) (Nat.two_pow_pos _)
    have va (f : Nat) : SExpr.evalF gDefs f cc address = ((h * 2 ^ w + d : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (vh f) (vpower f)) (vd f)
    have hlookup := lookup3a_app_value (F + k + 1) cc _ _ _ _ _ w i j k (h * 2 ^ w + d)
      (vw _) (vi _) (vj _) (vprev _) (va _) T hT hp1
    have hd : d < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlow : (h * 2 ^ w + d) % 2 ^ w = d := Nat.mul_add_mod_of_lt hd
    have hhigh : (h * 2 ^ w + d) / 2 ^ w = h := by
      rw [Nat.mul_comm h, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hd,
        Nat.add_zero]
    rw [hlow, hhigh] at hlookup
    have hrec := ih F cc previous (.var "wW") (.var "i") (.var "j") (.var "lHi")
      (.var "res") (vprev _) (vw _) (vi _) (vj _) (vh _) (vr _) hT
    have hp := hp1
    have vprime := pAt_app_value (F + k + 3) cc (.var "i") i (vi _) T.pr hT.1
    have hsum := valN_mod gDefs (F + k + 5) cc _ _ _ (T.pr i)
      (evalF_add_nat _ _ _ _ _ _ _ hrec hlookup) vprime (by omega)
    simpa only [d, round_arithmetic r w k ((T.gr i) ^ (h * 2 ^ (j * w))) (T.pr i)]
      using hsum

#verify_clean round_app_value
end FormalRV.Audit.Gidney2025.HoareLoop3Round
