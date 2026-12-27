import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables

/-!
# The window-table rows the first loop reads

This module evaluates the window-table rows the first loop reads, at the instance's tables `T`
(`HoareDlogTables.Tables`): `dwAtP(nP, wW, i, j, a)` is `DLW[(i*W1 + j)*2^wW + a]`, and `0` from the prime
index `nP` on (`dwAtP_app_value`); `dwPrev` is the row of the previous prime, `0` before the first
(`dwPrev_app_value`). The accumulator's telescoping invariant uses these values, without an assumed table
law.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareDlogValues
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareDlogTables

/-- Row `i` of the window table (`W1` windows of `2^w` addresses per prime), `0` from prime index
`p` on. -/
def dAtN (T : Tables) (p W1 w i j a : Nat) : Nat :=
  if p ≤ i then 0 else T.dw ((i * W1 + j) * 2 ^ w + a)

/-- The row of the previous prime, `0` before the first. -/
def dPrevN (T : Tables) (p W1 w i j a : Nat) : Nat :=
  if i = 0 then 0 else dAtN T p W1 w (i - 1) j a

/-- An entry is below `p - 1`, when the table entry is, at the index's prime. -/
theorem dAtN_lt (T : Tables) (p W1 w i j a : Nat)
    (h : T.dw ((i * W1 + j) * 2 ^ w + a) < T.pr i - 1) : dAtN T p W1 w i j a < T.pr i - 1 := by
  unfold dAtN
  split
  · omega
  · exact h

@[simp] theorem dAtN_tail (T : Tables) (p W1 w j a : Nat) : dAtN T p W1 w p j a = 0 := by
  simp [dAtN]

@[simp] theorem dPrevN_succ (T : Tables) (p W1 w i j a : Nat) :
    dPrevN T p W1 w (i + 1) j a = dAtN T p W1 w i j a := by simp [dPrevN]

/-- The previous row of prime `i + 1` is the row of prime `i`. -/
theorem dPrevN_succ_row (T : Tables) (p W1 w i : Nat) :
    dPrevN T p W1 w (i + 1) = dAtN T p W1 w i :=
  funext fun j ↦ funext fun a ↦ dPrevN_succ T p W1 w i j a

/-- Interpret the table row with its cut-off at the prime count. -/
theorem dwAtP_app_value (F : Nat) (c : Ctx) (P W I J A : SExpr) (p w i j a W1 : Nat)
    (T : Tables) (hT : T.At c) (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c P = (p : ℂ))
    (hw : SExpr.evalF gDefs (F + 2) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 2) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 2) c J = (j : ℂ))
    (ha : SExpr.evalF gDefs (F + 2) c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (.app "dwAtP" [P, W, I, J, A]) = (dAtN T p W1 w i j a : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "dwAtP") =
      some ("dwAtP", ⟨["nP", "wW", "i", "j", "a"], [],
        .iteCmp .le (.var "nP") (.var "i") (.lit 0)
          (.app "dwAt" [.var "wW", .var "i", .var "j", .var "a"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 2) c "dwAtP" "dwAtP" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp, hw, hi, hj, ha]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("a", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2) cc _ = _
  have vp (f : Nat) : SExpr.evalF gDefs f cc (.var "nP") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "a") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  exact valN_iteCmp_le gDefs (F + 2) cc _ _ _ _ p i _ (vp _) (vi _)
    (fun h ↦ by rw [dAtN, ite_eq_left h]; exact evalF_lit_any _ _ _ _)
    (fun h ↦ by
      rw [dAtN, ite_eq_right h]
      exact dwAt_app_value F cc _ _ _ _ w i j a W1 (vw _) (vi _) (vj _) (va _)
        (by simpa [cc, Ctx.lookupVar] using! hW1) T.dw hT.2.2)

/-- The previous row uses zero before the first prime and the exact preceding
row afterwards, including the final clearing iteration. -/
theorem dwPrev_app_value (F : Nat) (c : Ctx) (P W I J A : SExpr) (p w i j a W1 : Nat)
    (T : Tables) (hT : T.At c) (hW1 : c.lookupVar "W1" = (W1 : ℂ))
    (hp : SExpr.evalF gDefs (F + 3) c P = (p : ℂ))
    (hw : SExpr.evalF gDefs (F + 3) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 3) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 3) c J = (j : ℂ))
    (ha : SExpr.evalF gDefs (F + 3) c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (.app "dwPrev" [P, W, I, J, A]) = (dPrevN T p W1 w i j a : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "dwPrev") =
      some ("dwPrev", ⟨["nP", "wW", "i", "j", "a"], [],
        .iteCmp .eq (.var "i") (.lit 0) (.lit 0)
          (.app "dwAtP" [.var "nP", .var "wW", .sub (.var "i") (.lit 1), .var "j",
            .var "a"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 3) c "dwPrev" "dwPrev" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp, hw, hi, hj, ha]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("a", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 3) cc _ = _
  have vp (f : Nat) : SExpr.evalF gDefs f cc (.var "nP") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "a") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  exact valN_iteCmp_eq gDefs (F + 3) cc _ _ _ _ i 0 _ (vi _) (evalF_lit_any _ _ _ _)
    (fun h ↦ by rw [dPrevN, ite_eq_left h]; exact evalF_lit_any _ _ _ _)
    (fun h ↦ by
      rw [dPrevN, ite_eq_right h]
      exact dwAtP_app_value F cc _ _ _ _ _ p w (i - 1) j a W1 T hT
        (by simpa [cc, Ctx.lookupVar] using! hW1) (vp _) (vw _)
        (valN_sub _ _ _ _ _ i 1 (vi _) (evalF_lit_any _ _ _ _) (by omega)) (vj _) (va _))

#verify_clean dAtN_lt
#verify_clean dwAtP_app_value
#verify_clean dwPrev_app_value
end FormalRV.Audit.Gidney2025.HoareDlogValues
