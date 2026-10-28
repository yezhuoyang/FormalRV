import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Round

/-!
# Outer exponentiation recurrence of the third loop

The outer exponentiation recurrence accumulates precisely the processed exponent windows. Its inner calls use
the checked modular-multiplication formula. `outer_lookup` reads the parsed recurrence, and `outer_app_value`
shows that after `u` outer rounds it has exponentiated all bits below `(u+2)*w`; the capacity condition is the
source's residue-window handoff.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Outer
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs evalF_iteCmp_any)
open HoarePrimeArithmetic HoareLoop3Values HoareLoop3Round
open HoareDlogTables (Tables)

private def outerArgs (U W B I X R : SExpr) : List SExpr := [U, W, B, I, X, R]
private def previous : SExpr := .sub (.var "u") (.lit 1)
private def roundIndex : SExpr := .add previous (.lit 2)
private def chunk : SExpr := .mod (.shr (.var "dlog") (.mul roundIndex (.var "wW")))
  (.pow (.lit 2) (.var "wW"))
private def recursiveArgs : List SExpr := outerArgs previous (.var "wW") (.var "WB")
  (.var "i") (.var "dlog") (.var "res")

private theorem outer_lookup : gDefs.find? (fun p ↦ p.1 == "l3Outer") =
    some ("l3Outer", ⟨["u", "wW", "WB", "i", "dlog", "res"], [],
      .iteCmp .eq (.var "u") (.lit 0) (.var "res")
        (.app "l3Round" [.var "WB", .var "wW", .var "i", roundIndex, chunk,
          .app "l3Outer" recursiveArgs])⟩) := rfl

/-- After u outer rounds, the parsed recurrence has exponentiated all bits below
`(u+2)*w`. The capacity condition is the source's residue-window handoff. -/
theorem outer_app_value (u F : Nat) (c : Ctx) (U W B I X R : SExpr) (w wb i x : Nat)
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i)
    (hu : SExpr.evalF gDefs (F + 2 * u + wb + 5) c U = (u : ℂ))
    (hw : SExpr.evalF gDefs (F + 2 * u + wb + 5) c W = (w : ℂ))
    (hb : SExpr.evalF gDefs (F + 2 * u + wb + 5) c B = (wb : ℂ))
    (hi : SExpr.evalF gDefs (F + 2 * u + wb + 5) c I = (i : ℂ))
    (hx : SExpr.evalF gDefs (F + 2 * u + wb + 5) c X = (x : ℂ))
    (hr : SExpr.evalF gDefs (F + 2 * u + wb + 5) c R =
      (((T.gr i) ^ (x % 2 ^ (2 * w)) % T.pr i : Nat) : ℂ))
    (hcap : T.pr i ≤ 2 ^ (wb * w)) :
    SExpr.evalF gDefs (F + 2 * u + wb + 6) c (.app "l3Outer" (outerArgs U W B I X R)) =
      (((T.gr i) ^ (x % 2 ^ ((u + 2) * w)) % T.pr i : Nat) : ℂ) := by
  induction u generalizing F c U W B I X R with
  | zero =>
    rw [evalF_app_any gDefs (F + 2 * 0 + wb + 5) c "l3Outer" "l3Outer" _ _ outer_lookup]
    simp only [outerArgs, List.map_cons, List.map_nil, hu, hw, hb, hi, hx, hr]
    rw [evalF_iteCmp_any, evalF_var_any, evalF_lit_any]
    norm_num [Ctx.lookupVar, cmpHolds, evalF_var_any]
    rfl
  | succ u ih =>
    have hf : F + 2 * (u + 1) + wb + 5 = F + 2 * u + wb + 7 := by omega
    rw [hf] at hu hw hb hi hx hr
    rw [show F + 2 * (u + 1) + wb + 6 = (F + 2 * u + wb + 7) + 1 by omega,
      evalF_app_any gDefs (F + 2 * u + wb + 7) c "l3Outer" "l3Outer" _ _ outer_lookup]
    simp only [outerArgs, List.map_cons, List.map_nil, hu, hw, hb, hi, hx, hr]
    let cc : Ctx := { c with vars := [("u", ((u + 1 : Nat) : ℂ)), ("wW", (w : ℂ)),
      ("WB", (wb : ℂ)), ("i", (i : ℂ)), ("dlog", (x : ℂ)),
      ("res", (((T.gr i) ^ (x % 2 ^ (2 * w)) % T.pr i : Nat) : ℂ))] ++ c.vars }
    change SExpr.evalF gDefs (F + 2 * u + wb + 7) cc _ = _
    have vu (f : Nat) : SExpr.evalF gDefs f cc (.var "u") = ((u + 1 : Nat) : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vb (f : Nat) : SExpr.evalF gDefs f cc (.var "WB") = (wb : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vx (f : Nat) : SExpr.evalF gDefs f cc (.var "dlog") = (x : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vr (f : Nat) : SExpr.evalF gDefs f cc (.var "res") =
        (((T.gr i) ^ (x % 2 ^ (2 * w)) % T.pr i : Nat) : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vprev (f : Nat) : SExpr.evalF gDefs f cc previous = (u : ℂ) := by
      simpa only [Nat.add_sub_cancel] using
        valN_sub gDefs f cc _ _ (u + 1) 1 (vu f) (evalF_lit_any _ _ _ _) (by omega)
    have vj (f : Nat) : SExpr.evalF gDefs f cc roundIndex = ((u + 2 : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (vprev f) (evalF_lit_any _ _ _ _)
    have vchunk (f : Nat) : SExpr.evalF gDefs f cc chunk =
        ((x / 2 ^ ((u + 2) * w) % 2 ^ w : Nat) : ℂ) :=
      valN_mod _ _ _ _ _ _ _
        (valN_shr _ _ _ _ _ _ _ (vx f) (evalF_mul_nat _ _ _ _ _ _ _ (vj f) (vw f)))
        (valN_pow _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) (vw f)) (Nat.two_pow_pos _)
    rw [evalF_iteCmp_any, vu, evalF_lit_any]
    have hcond : cmpHolds .eq ((u + 1 : Nat) : ℂ) (0 : ℂ) = false := by
      simp only [cmpHolds, decide_eq_false_iff_not]
      exact_mod_cast Nat.succ_ne_zero u
    simp only [Nat.cast_zero, hcond, Bool.false_eq_true, ↓reduceIte]
    have hrec := ih F cc previous (.var "wW") (.var "WB") (.var "i") (.var "dlog")
      (.var "res") hT (vprev _) (vw _) (vb _) (vi _) (vx _) (vr _)
    have hround := round_app_value wb (F + 2 * u + 2) cc (.var "WB") (.var "wW")
      (.var "i") roundIndex chunk (.app "l3Outer" recursiveArgs) w i (u + 2)
      (x / 2 ^ ((u + 2) * w) % 2 ^ w) ((T.gr i) ^ (x % 2 ^ ((u + 2) * w)) % T.pr i)
      (vb _) (vw _) (vi _) (vj _) (vchunk _) (by
        rw [show F + 2 * u + 2 + wb + 4 = F + 2 * u + wb + 6 by omega]
        exact hrec) T hT hp1
    have hp : 0 < T.pr i := by omega
    rw [Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans_le hcap), Nat.mod_mul_mod,
      ← pow_add, ← window_succ] at hround
    rw [show F + 2 * u + 2 + wb + 5 = F + 2 * u + wb + 7 by omega] at hround
    exact hround

#verify_clean outer_app_value
end FormalRV.Audit.Gidney2025.HoareLoop3Outer
