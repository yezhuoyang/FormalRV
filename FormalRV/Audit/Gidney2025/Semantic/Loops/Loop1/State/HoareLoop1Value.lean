import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Lookup

/-!
# Accumulated value of the parsed first loop

This module shows that the parsed first loop accumulates the lookup values across exponent windows.
`pyLoop1At_app_value` evaluates the source's window loop `pyLoop1At`, including arbitrary cleanly bounded
input, to the input plus the window sum `windowSum` modulo `2^d`, and `pyLoop1_app_value` gives the same
checked accumulator value for the canonical `pyLoop1` wrapper.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Value
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs evalF_iteCmp_any)
open HoareDlogValues HoareLoop1Lookup HoareDlogTables

def windowSum (T : Tables) (j p W1 D w i y : Nat) : Nat :=
  ∑ k ∈ Finset.range j, delta T p W1 D w i k (y / 2 ^ (k * w) % 2 ^ w)

private def args (J P M D W I X Y : SExpr) : List SExpr := [J, P, M, D, W, I, X, Y]
private def prev : SExpr := .sub (.var "j") (.lit 1)
private def power : SExpr := .pow (.lit 2) (.var "DW")
private def address : SExpr := .mod (.shr (.var "y") (.mul prev (.var "wW")))
  (.pow (.lit 2) (.var "wW"))
private def recursiveArgs : List SExpr := args prev (.var "nP") (.var "mxW")
  (.var "DW") (.var "wW") (.var "i") (.var "x0") (.var "y")

private theorem loop_shape : gDefs.find? (fun q ↦ q.1 == "pyLoop1At") =
    some ("pyLoop1At", ⟨["j", "nP", "mxW", "DW", "wW", "i", "x0", "y"], [],
      .iteCmp .eq (.var "j") (.lit 0) (.var "x0")
        (.mod (.add (.app "pyLoop1At" recursiveArgs)
          (.app "lookup1" [.var "nP", .var "mxW", .var "DW", .var "wW", .var "i",
            prev, address])) power)⟩) := rfl

/-- Actual window-loop evaluation, including arbitrary cleanly bounded input. -/
theorem pyLoop1At_app_value (j F : Nat) (c : Ctx) (J P M D W I X Y : SExpr)
    (p mx d w i x y : Nat) (T : Tables) (hT : T.At c) (W1 : Nat)
    (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hJ : SExpr.evalF gDefs (F + j + w + 7) c J = (j : ℂ))
    (hP : SExpr.evalF gDefs (F + j + w + 7) c P = (p : ℂ))
    (hM : SExpr.evalF gDefs (F + j + w + 7) c M = (mx : ℂ))
    (hD : SExpr.evalF gDefs (F + j + w + 7) c D = (d : ℂ))
    (hW : SExpr.evalF gDefs (F + j + w + 7) c W = (w : ℂ))
    (hI : SExpr.evalF gDefs (F + j + w + 7) c I = (i : ℂ))
    (hX : SExpr.evalF gDefs (F + j + w + 7) c X = (x : ℂ))
    (hY : SExpr.evalF gDefs (F + j + w + 7) c Y = (y : ℂ))
    (hx : x < 2 ^ d) :
    SExpr.evalF gDefs (F + j + w + 8) c (.app "pyLoop1At" (args J P M D W I X Y)) =
      (((x + windowSum T j p W1 d w i y) % 2 ^ d : Nat) : ℂ) := by
  induction j generalizing F c J P M D W I X Y with
  | zero =>
    rw [evalF_app_any gDefs (F + 0 + w + 7) c "pyLoop1At" "pyLoop1At" _ _ loop_shape]
    simp only [args, List.map_cons, List.map_nil, hJ, hP, hM, hD, hW, hI, hX, hY]
    rw [evalF_iteCmp_any, evalF_var_any, evalF_lit_any]
    norm_num [Ctx.lookupVar, cmpHolds, evalF_var_any, windowSum, Nat.mod_eq_of_lt hx]
    rfl
  | succ j ih =>
    rw [evalF_app_any gDefs (F + (j + 1) + w + 7) c "pyLoop1At" "pyLoop1At" _ _ loop_shape]
    simp only [args, List.map_cons, List.map_nil, hJ, hP, hM, hD, hW, hI, hX, hY]
    let cc : Ctx := { c with vars :=
      [("j", ((j + 1 : Nat) : ℂ)), ("nP", (p : ℂ)), ("mxW", (mx : ℂ)), ("DW", (d : ℂ)),
        ("wW", (w : ℂ)), ("i", (i : ℂ)), ("x0", (x : ℂ)), ("y", (y : ℂ))] ++ c.vars }
    rw [show F + (j + 1) + w + 7 = F + j + w + 8 by omega]
    change SExpr.evalF gDefs (F + j + w + 8) cc _ = _
    have vJ (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = ((j + 1 : Nat) : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vP (f : Nat) : SExpr.evalF gDefs f cc (.var "nP") = (p : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vM (f : Nat) : SExpr.evalF gDefs f cc (.var "mxW") = (mx : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vD (f : Nat) : SExpr.evalF gDefs f cc (.var "DW") = (d : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vW (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vI (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vX (f : Nat) : SExpr.evalF gDefs f cc (.var "x0") = (x : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vY (f : Nat) : SExpr.evalF gDefs f cc (.var "y") = (y : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vprev (f : Nat) : SExpr.evalF gDefs f cc prev = (j : ℂ) := by
      simpa only [Nat.add_sub_cancel] using
        valN_sub gDefs f cc _ _ (j + 1) 1 (vJ f) (evalF_lit_any _ _ _ _) (by omega)
    have vpow (f : Nat) : SExpr.evalF gDefs f cc power = ((2 ^ d : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 d (evalF_lit_any _ _ _ _) (vD f)
    have va (f : Nat) : SExpr.evalF gDefs f cc address =
        ((y / 2 ^ (j * w) % 2 ^ w : Nat) : ℂ) :=
      valN_mod _ _ _ _ _ _ _
        (valN_shr _ _ _ _ _ _ _ (vY f) (evalF_mul_nat _ _ _ _ _ _ _ (vprev f) (vW f)))
        (valN_pow _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) (vW f)) (Nat.two_pow_pos _)
    have cW1 : cc.lookupVar "W1" = (W1 : ℂ) := by simpa [cc, Ctx.lookupVar] using hW1
    have hrec := ih F cc prev (.var "nP") (.var "mxW") (.var "DW") (.var "wW")
      (.var "i") (.var "x0") (.var "y") hT cW1 (vprev _) (vP _) (vM _) (vD _)
      (vW _) (vI _) (vX _) (vY _)
    have hlookup := lookup1_app_value (F + j + 1) cc _ _ _ _ _ _ _
      p mx d w i j (y / 2 ^ (j * w) % 2 ^ w) T hT W1 cW1
      (vP _) (vM _) (vD _) (vW _) (vI _) (vprev _) (va _)
    rw [show F + j + 1 + w + 7 = F + j + w + 8 by omega] at hlookup
    rw [evalF_iteCmp_any, vJ, evalF_lit_any]
    have hcond : cmpHolds .eq ((j + 1 : Nat) : ℂ) (0 : ℂ) = false := by
      simp only [cmpHolds, decide_eq_false_iff_not]
      exact_mod_cast Nat.succ_ne_zero j
    simp only [Nat.cast_zero, hcond, Bool.false_eq_true, ↓reduceIte]
    have hval := valN_mod gDefs (F + j + w + 8) cc _ _
      ((x + windowSum T j p W1 d w i y) % 2 ^ d +
        delta T p W1 d w i j (y / 2 ^ (j * w) % 2 ^ w) % 2 ^ d) (2 ^ d)
      (evalF_add_nat _ _ _ _ _ _ _ hrec hlookup) (vpow _) (Nat.two_pow_pos _)
    simpa only [windowSum, Finset.sum_range_succ, ← Nat.add_mod, Nat.add_assoc] using hval

/-- The canonical pyLoop1 wrapper has the same checked accumulator value. -/
theorem pyLoop1_app_value (F : Nat) (c : Ctx) (P M D W J I X Y : SExpr)
    (p mx d w j i x y : Nat) (T : Tables) (hT : T.At c) (W1 : Nat)
    (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hP : SExpr.evalF gDefs (F + j + w + 8) c P = (p : ℂ))
    (hM : SExpr.evalF gDefs (F + j + w + 8) c M = (mx : ℂ))
    (hD : SExpr.evalF gDefs (F + j + w + 8) c D = (d : ℂ))
    (hW : SExpr.evalF gDefs (F + j + w + 8) c W = (w : ℂ))
    (hJ : SExpr.evalF gDefs (F + j + w + 8) c J = (j : ℂ))
    (hI : SExpr.evalF gDefs (F + j + w + 8) c I = (i : ℂ))
    (hX : SExpr.evalF gDefs (F + j + w + 8) c X = (x : ℂ))
    (hY : SExpr.evalF gDefs (F + j + w + 8) c Y = (y : ℂ))
    (hx : x < 2 ^ d) :
    SExpr.evalF gDefs (F + j + w + 9) c (.app "pyLoop1" [P, M, D, W, J, I, X, Y]) =
      (((x + windowSum T j p W1 d w i y) % 2 ^ d : Nat) : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "pyLoop1") =
      some ("pyLoop1", ⟨["nP", "mxW", "DW", "wW", "WW", "i", "x0", "y"], [],
        .app "pyLoop1At" [.var "WW", .var "nP", .var "mxW", .var "DW", .var "wW",
          .var "i", .var "x0", .var "y"]⟩) := rfl
  rw [evalF_app_any gDefs (F + j + w + 8) c "pyLoop1" "pyLoop1" _ _ hd]
  simp only [List.map_cons, List.map_nil, hJ, hP, hM, hD, hW, hI, hX, hY]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("mxW", (mx : ℂ)), ("DW", (d : ℂ)),
    ("wW", (w : ℂ)), ("WW", (j : ℂ)), ("i", (i : ℂ)), ("x0", (x : ℂ)), ("y", (y : ℂ))]
      ++ c.vars }
  change SExpr.evalF gDefs (F + j + w + 8) cc _ = _
  apply pyLoop1At_app_value j F cc _ _ _ _ _ _ _ _ p mx d w i x y T hT W1
    (by simpa [cc, Ctx.lookupVar] using hW1) <;>
    first | exact hx | simp [cc, evalF_var_any, Ctx.lookupVar]

#verify_clean pyLoop1At_app_value
#verify_clean pyLoop1_app_value
end FormalRV.Audit.Gidney2025.HoareLoop1Value
