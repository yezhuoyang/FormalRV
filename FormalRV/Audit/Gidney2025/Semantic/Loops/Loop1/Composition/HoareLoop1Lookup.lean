import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogValues

/-!
# Lookup table entry of the first loop

This module evaluates the actual `lookup1` table entry (`lookup1_app_value`): this prime's window
logarithm minus the previous prime's, modulo `2^D`, the reversible accumulator width. `delta` is the
entry before that reduction; the subtraction is interpreted only after proving its natural-number bound.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Lookup
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareDlogValues HoareDlogTables

/-- The table entry of window `j` at address `a`, before its reduction modulo `2^D`: the row of
prime `i` minus the row of prime `i - 1`. -/
def delta (T : Tables) (p W1 D w i j a : Nat) : Nat :=
  dAtN T p W1 w i j a + 2 ^ D - dPrevN T p W1 w i j a % 2 ^ D

private def power : SExpr := .pow (.lit 2) (.var "DW")
private def rowArgs : List SExpr := [.var "nP", .var "wW", .var "i", .var "j", .var "addr"]

private theorem lookup_shape : gDefs.find? (fun q ↦ q.1 == "lookup1") =
    some ("lookup1", ⟨["nP", "mxW", "DW", "wW", "i", "j", "addr"], [],
      .mod (.sub (.add (.app "dwAtP" rowArgs) power) (.mod (.app "dwPrev" rowArgs) power))
        power⟩) := rfl

/-- The source lookup is the current-minus-previous window-table entry. Its modulus is the
reversible accumulator width. -/
theorem lookup1_app_value (F : Nat) (c : Ctx) (P M D W I J A : SExpr)
    (p mx d w i j a : Nat) (T : Tables) (hT : T.At c) (W1 : Nat)
    (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hP : SExpr.evalF gDefs (F + w + 6) c P = (p : ℂ))
    (hM : SExpr.evalF gDefs (F + w + 6) c M = (mx : ℂ))
    (hD : SExpr.evalF gDefs (F + w + 6) c D = (d : ℂ))
    (hW : SExpr.evalF gDefs (F + w + 6) c W = (w : ℂ))
    (hI : SExpr.evalF gDefs (F + w + 6) c I = (i : ℂ))
    (hJ : SExpr.evalF gDefs (F + w + 6) c J = (j : ℂ))
    (hA : SExpr.evalF gDefs (F + w + 6) c A = (a : ℂ))
    : SExpr.evalF gDefs (F + w + 7) c (.app "lookup1" [P, M, D, W, I, J, A]) =
      ((delta T p W1 d w i j a % 2 ^ d : Nat) : ℂ) := by
  rw [evalF_app_any gDefs (F + w + 6) c "lookup1" "lookup1" _ _ lookup_shape]
  simp only [List.map_cons, List.map_nil, hP, hM, hD, hW, hI, hJ, hA]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("mxW", (mx : ℂ)), ("DW", (d : ℂ)),
    ("wW", (w : ℂ)), ("i", (i : ℂ)), ("j", (j : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + w + 6) cc _ = _
  have cW1 : cc.lookupVar "W1" = (W1 : ℂ) := by simpa [cc, Ctx.lookupVar] using! hW1
  have vP (f : Nat) : SExpr.evalF gDefs f cc (.var "nP") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vD (f : Nat) : SExpr.evalF gDefs f cc (.var "DW") = (d : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vW (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vI (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vJ (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vA (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vpow (f : Nat) : SExpr.evalF gDefs f cc power = ((2 ^ d : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 d (evalF_lit_any _ _ _ _) (vD f)
  have hnow : SExpr.evalF gDefs (F + w + 6) cc (.app "dwAtP" rowArgs) =
      (dAtN T p W1 w i j a : ℂ) :=
    dwAtP_app_value (F + w + 3) cc _ _ _ _ _ p w i j a W1 T hT cW1 (vP _) (vW _) (vI _) (vJ _)
      (vA _)
  have hprev : SExpr.evalF gDefs (F + w + 6) cc (.app "dwPrev" rowArgs) =
      (dPrevN T p W1 w i j a : ℂ) :=
    dwPrev_app_value (F + w + 2) cc _ _ _ _ _ p w i j a W1 T hT cW1 (vP _) (vW _) (vI _) (vJ _)
      (vA _)
  exact valN_mod gDefs (F + w + 6) cc _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hnow (vpow _))
      (valN_mod _ _ _ _ _ _ _ hprev (vpow _) (Nat.two_pow_pos _))
      (by have := Nat.mod_lt (dPrevN T p W1 w i j a) (Nat.two_pow_pos d); omega))
    (vpow _) (Nat.two_pow_pos _)

#verify_clean lookup1_app_value
end FormalRV.Audit.Gidney2025.HoareLoop1Lookup
