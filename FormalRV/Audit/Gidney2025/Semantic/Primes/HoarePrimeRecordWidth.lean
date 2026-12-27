import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Verifier.ProofGate

/-!
# The parsed prime-loop record width

This module shows that the parsed prime-loop record width is a nonnegative linear function of the iteration
count, which connects a loop's allocation to each callee interval. `widthInt` is the integer form, which
keeps honest subtraction while checking the source expression; `width_app_value` evaluates the source count
and `widthInt_nonneg` proves it nonnegative.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoarePrimeRecordWidth
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)

/-- Integer form retains honest subtraction while checking the source expression. -/
def widthInt (v : String → Nat) : Int :=
  (v "W1" : Int) * (2 ^ v "w1" - v "w1" + 2 * v "D" - 2) +
  (v "D" - (v "cl" : Int)) * (v "D" + v "cl" - 2) +
  (2 ^ (2 * v "w3") - 2 * v "w3" - 1 +
    (v "W3a" - (2 : Int)) *
      (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1) +
    v "ell" + 1) +
  v "W4" * (2 * (2 ^ v "w4" - v "w4") + 5 * v "f" +
    2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) - v "w4") +
  ((v "W3a" - (2 : Int)) * (2 * v "W3b" *
    (2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" + 5 +
      2 * (2 ^ v "w3" - v "w3" - 1))) +
    2 * v "ell" + 2 + 2 * (2 ^ v "w3" - v "w3" - 1)) +
  (v "D" - (v "cl" : Int)) * (v "D" + v "cl" - 2)

private def widthBody : SExpr :=
  match ((gDefs.find? (fun q ↦ q.1 == "cWidthPrimes")).map
      (fun (q : String × Defn) ↦ q.2.body) : Option SExpr) with
  | some (SExpr.mul _ body) => body
  | _ => .lit 0

private theorem width_shape : gDefs.find? (fun q ↦ q.1 == "cWidthPrimes") =
    some ("cWidthPrimes", ⟨["nP"], [], .mul (.var "nP") widthBody⟩) := rfl

/-- Evaluate the actual source count without assuming that it is a cost function. -/
theorem width_app_value (F : Nat) (c : Ctx) (v : String → Nat) (N : SExpr) (n : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hn : SExpr.evalF gDefs F c N = (n : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (.app "cWidthPrimes" [N]) =
      (((n : Int) * widthInt v : Int) : ℂ) := by
  rw [evalF_app_any gDefs F c "cWidthPrimes" "cWidthPrimes" _ _ width_shape]
  simp only [List.map_cons, List.map_nil, hn]
  let cc : Ctx := { c with vars := [("nP", (n : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs F cc _ = _
  have vv (name : String) (hne : name ≠ "nP") :
      SExpr.evalF gDefs F cc (.var name) = (v name : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar, Ne.symm hne] using! hv name
  have vn : SExpr.evalF gDefs F cc (.var "nP") = (n : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp (name : String) (hne : name ≠ "nP") :
      SExpr.evalF gDefs F cc (.pow (.lit 2) (.var name)) = ((2 ^ v name : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 (v name) (evalF_lit_any _ _ _ _) (vv name hne)
  have vp3 := valN_pow gDefs F cc (.lit 2) (.mul (.lit 2) (.var "w3"))
    2 (2 * v "w3") (evalF_lit_any _ _ _ _)
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv "w3" (by decide)))
  have vh := valN_fdiv gDefs F cc (.var "w4") (.lit 2) (v "w4") 2
    (vv "w4" (by decide)) (evalF_lit_any _ _ _ _) (by omega)
  have vl := valN_sub gDefs F cc (.var "w4") (.fdiv (.var "w4") (.lit 2))
    (v "w4") (v "w4" / 2) (vv "w4" (by decide)) vh (Nat.div_le_self _ _)
  have vph := valN_pow gDefs F cc (.lit 2) (.fdiv (.var "w4") (.lit 2))
    2 (v "w4" / 2) (evalF_lit_any _ _ _ _) vh
  have vpl := valN_pow gDefs F cc (.lit 2)
    (.sub (.var "w4") (.fdiv (.var "w4") (.lit 2)))
    2 (v "w4" - v "w4" / 2) (evalF_lit_any _ _ _ _) vl
  conv_lhs => arg 4; simp [widthBody, gDefs]
  simp only [evalF_add_any, evalF_sub_any, evalF_mul_any,
    vp "w1" (by decide), vp "w3" (by decide), vp "w4" (by decide), vp3, vph, vpl,
    vn, vv "W1" (by decide), vv "w1" (by decide), vv "D" (by decide),
    vv "cl" (by decide), vv "w3" (by decide), vv "W3a" (by decide),
    vv "W3b" (by decide), vv "ell" (by decide), vv "W4" (by decide),
    vv "w4" (by decide), vv "f" (by decide), evalF_lit_any]
  simp [widthInt]

theorem widthInt_nonneg (v : String → Nat) (hD : 2 ≤ v "D")
    (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") : 0 ≤ widthInt v := by
  have pow_gap (n : Nat) : (0 : Int) ≤ 2 ^ n - n - 1 := by
    have h : (n : Int) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    omega
  have hp1 := pow_gap (v "w1")
  have hp3 := pow_gap (2 * v "w3")
  have hp3s := pow_gap (v "w3")
  have hp4 := pow_gap (v "w4")
  have hh := pow_gap (v "w4" / 2)
  have hl := pow_gap (v "w4" - v "w4" / 2)
  have hc : (0 : Int) ≤ v "D" - (v "cl" : Int) := by omega
  have hd : (0 : Int) ≤ v "D" + v "cl" - 2 := by omega
  have hwa : (0 : Int) ≤ v "W3a" - (2 : Int) := by omega
  have h1 : (0 : Int) ≤ 2 ^ v "w1" - v "w1" + 2 * v "D" - 2 := by omega
  have h3 : (0 : Int) ≤ 2 ^ (2 * v "w3") - 2 * v "w3" - 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using! hp3
  have h3b : (0 : Int) ≤ 2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell" := by omega
  have hsplit : ((v "w4" / 2 : Nat) : Int) + (v "w4" - v "w4" / 2 : Nat) = v "w4" := by
    exact_mod_cast Nat.add_sub_of_le (Nat.div_le_self (v "w4") 2)
  have h4 : (0 : Int) ≤ 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" +
      2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) - v "w4" := by omega
  unfold widthInt
  positivity

#verify_clean width_app_value
#verify_clean widthInt_nonneg
end FormalRV.Audit.Gidney2025.HoarePrimeRecordWidth
