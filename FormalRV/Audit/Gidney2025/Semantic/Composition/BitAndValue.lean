import FormalRV.Audit.Gidney2025.Semantic.Cleanup.VentCorrect
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Adders

/-!
# Source `bitAnd` and the exact vent coefficient

This module bridges the source's recursive `bitAnd` (`parsed_definition`) to the numerical word
`BasisRail.andNN`, whose bit properties already exist; only the source evaluator's differently named
recursion needs the bridge (`value_at`, `value_mod`), with explicit fuel. It then evaluates the exact
coefficient in `ventCorrectAt`: `vent_exponent_value` shows that the exponent is the source's
`popCountBelow(width, bitAnd(width,mr,y))`, and `vent_phase_matches_source` gives the maintained vector
action with precisely the coefficient written by the parsed row. The module retains the vector phase and
does not infer a coherent feed-forward channel from a basis row; records are explicitly assigned by
`vcIn`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.BitAndValue

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gPopCountBelow_app_value)
open FormalRV.Audit.Gidney2025.SemanticProof
  (vcPhase vcPhExp vcU vcIn ventCorrectAt_phase)

private def body : SExpr :=
  .iteCmp .eq (.var "n") (.lit 0) (.lit 0)
    (.add (.app "bitAnd" [.sub (.var "n") (.lit 1), .var "x", .var "y"])
      (.mul
        (.mul (.app "bit" [.var "x", .sub (.var "n") (.lit 1)])
          (.app "bit" [.var "y", .sub (.var "n") (.lit 1)]))
        (.pow (.lit 2) (.sub (.var "n") (.lit 1)))))

theorem parsed_definition : gDefs.find? (fun p ↦ p.1 == "bitAnd") =
    some ("bitAnd", { params := ["n", "x", "y"], body := body }) := rfl

private theorem bit_lookup : gDefs.find? (fun p ↦ p.1 == "bit") =
    some ("bit", {
      params := ["e", "k"]
      body := .mod (.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

private theorem unfold_call (F : Nat) (c : Ctx) (N X Y : SExpr) :
    SExpr.evalF gDefs (F + 1) c (.app "bitAnd" [N, X, Y]) =
      SExpr.evalF gDefs F { c with vars :=
        [("n", SExpr.evalF gDefs F c N), ("x", SExpr.evalF gDefs F c X),
          ("y", SExpr.evalF gDefs F c Y)] ++ c.vars } body := by
  conv_lhs => rw [SExpr.evalF]
  rw [parsed_definition]
  rfl

/-- Entering each recursive source call consumes one fuel level. Argument expressions are
evaluated at the predecessor fuel, exactly as in the existing `andN_value_at` interface. -/
theorem value_at (x y : Nat) : ∀ (n F : Nat) (c : Ctx) (N X Y : SExpr),
    SExpr.evalF gDefs (F + n) c N = (n : ℂ) →
    SExpr.evalF gDefs (F + n) c X = (x : ℂ) →
    SExpr.evalF gDefs (F + n) c Y = (y : ℂ) →
    SExpr.evalF gDefs (F + (n + 1)) c (.app "bitAnd" [N, X, Y]) =
      (andNN n x y : ℂ) := by
  intro n
  induction n with
  | zero =>
      intro F c N X Y hn _ _
      simp only [Nat.add_zero] at hn
      rw [unfold_call, hn]
      refine valN_iteCmp_eq gDefs F _ _ _ _ _ 0 0 (andNN 0 x y)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hn; exact (hn rfl).elim
  | succ k ih =>
      intro F c N X Y hn hx hy
      rw [show F + (k + 1 + 1) = (F + (k + 1)) + 1 by omega,
        unfold_call, hn, hx, hy]
      let cc : Ctx := { c with vars :=
        [("n", ((k + 1 : Nat) : ℂ)), ("x", (x : ℂ)), ("y", (y : ℂ))] ++ c.vars }
      have vn (f) : SExpr.evalF gDefs f cc (.var "n") = ((k + 1 : Nat) : ℂ) :=
        valN_var _ _ _ _ _ rfl
      have vx (f) : SExpr.evalF gDefs f cc (.var "x") = (x : ℂ) :=
        valN_var _ _ _ _ _ rfl
      have vy (f) : SExpr.evalF gDefs f cc (.var "y") = (y : ℂ) :=
        valN_var _ _ _ _ _ rfl
      have vp (f) : SExpr.evalF gDefs f cc (.sub (.var "n") (.lit 1)) = (k : ℂ) := by
        simpa using! valN_sub gDefs f cc (.var "n") (.lit 1) (k + 1) 1
          (vn f) (evalF_lit_any _ _ _ _) (by omega)
      have hrec := ih F cc (.sub (.var "n") (.lit 1)) (.var "x") (.var "y")
        (vp _) (vx _) (vy _)
      have bx : SExpr.evalF gDefs (F + (k + 1)) cc
          (.app "bit" [.var "x", .sub (.var "n") (.lit 1)]) = (bitN x k : ℂ) := by
        rw [show F + (k + 1) = (F + k) + 1 by omega]
        exact bit_value_gen gDefs bit_lookup (F + k) cc _ _ x k (vx _) (vp _)
      have by' : SExpr.evalF gDefs (F + (k + 1)) cc
          (.app "bit" [.var "y", .sub (.var "n") (.lit 1)]) = (bitN y k : ℂ) := by
        rw [show F + (k + 1) = (F + k) + 1 by omega]
        exact bit_value_gen gDefs bit_lookup (F + k) cc _ _ y k (vy _) (vp _)
      refine valN_iteCmp_eq gDefs (F + (k + 1)) cc _ _ _ _ (k + 1) 0
        (andNN (k + 1) x y) (vn _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro h; omega
      · intro _
        exact evalF_add_nat _ _ _ _ _ (andNN k x y) ((bitN x k * bitN y k) * 2^k) hrec
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ bx by')
            (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) (vp _)))

theorem andNN_eq_mod (n x y : Nat) : andNN n x y = (x &&& y) % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · simp [Nat.testBit_mod_two_pow, hj, testBit_andNN x y n j hj, Nat.testBit_and]
  · have hh := Nat.testBit_lt_two_pow
      ((andNN_lt n x y).trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n ≤ j)))
    simp [Nat.testBit_mod_two_pow, hj, hh]

theorem value_mod (n F x y : Nat) (c : Ctx) (N X Y : SExpr)
    (hn : SExpr.evalF gDefs (F + n) c N = (n : ℂ))
    (hx : SExpr.evalF gDefs (F + n) c X = (x : ℂ))
    (hy : SExpr.evalF gDefs (F + n) c Y = (y : ℂ)) :
    SExpr.evalF gDefs (F + (n + 1)) c (.app "bitAnd" [N, X, Y]) =
      (((x &&& y) % 2^n : Nat) : ℂ) := by
  rw [value_at x y n F c N X Y hn hx hy, andNN_eq_mod]

private theorem popCount_andNN (n x y : Nat) :
    popCount (andNN n x y) n = popCount (x &&& y) n := by
  unfold popCount
  congr 1
  apply List.filter_congr
  intro j hj
  rw [testBit_andNN x y n j (List.mem_range.mp hj), Nat.testBit_and]

/-- The exponent is the source's actual `popCountBelow(width, bitAnd(width,mr,y))`. -/
theorem vent_exponent_value (F width mr y : Nat) (c : Ctx)
    (hw : c.lookupVar "width" = (width : ℂ))
    (hm : c.lookupVar "mr" = (mr : ℂ)) (hy : c.lookupVar "y" = (y : ℂ)) :
    SExpr.evalF gDefs (F + width + 2) c vcPhExp = (popCount (mr &&& y) width : ℂ) := by
  rw [vcPhExp, gPopCountBelow_app_value (F + width) c _ _ width (andNN width mr y)
    (valN_var _ _ _ _ _ hw) ?_, popCount_andNN]
  exact value_at mr y width F c _ _ _ (valN_var _ _ _ _ _ hw)
    (valN_var _ _ _ _ _ hm) (valN_var _ _ _ _ _ hy)

theorem vent_phase_value (F width mr y : Nat) (c : Ctx)
    (hw : c.lookupVar "width" = (width : ℂ))
    (hm : c.lookupVar "mr" = (mr : ℂ)) (hy : c.lookupVar "y" = (y : ℂ)) :
    SExpr.evalF gDefs (F + width + 2) c vcPhase =
      (-1 : ℂ) ^ popCount (mr &&& y) width := by
  rw [vcPhase, evalF_pow_any, vent_exponent_value F width mr y c hw hm hy]
  simp [evalF_neg_any, evalF_lit_any, toI_natCast, zpow_natCast]

/-- The maintained vector action with precisely the coefficient written by the parsed row.
Records are explicitly assigned by `vcIn`; this is not a claim for arbitrary record coherence. -/
theorem vent_phase_matches_source (F dim mB st tB tS width mr y : Nat) (c : Ctx)
    (hw : c.lookupVar "width" = (width : ℂ))
    (hm : c.lookupVar "mr" = (mr : ℂ)) (hy : c.lookupVar "y" = (y : ℂ))
    (hst : 0 < st) (htS : 0 < tS)
    (ht : ∀ k, k < width → tB + tS * k < dim)
    (hdisj : ∀ i j, i < width → j < width → tB + tS * i ≠ mB + st * j) :
    vcU dim mB st tB tS (vcIn mB st tB tS width mr y) width *
      f_to_vec dim (vcIn mB st tB tS width mr y) =
        (SExpr.evalF gDefs (F + width + 2) c vcPhase) •
          f_to_vec dim (vcIn mB st tB tS width mr y) := by
  rw [vent_phase_value F width mr y c hw hm hy]
  exact ventCorrectAt_phase dim mB st tB tS width mr y hst htS ht hdisj

#verify_clean parsed_definition
#verify_clean value_at
#verify_clean andNN_eq_mod
#verify_clean value_mod
#verify_clean vent_exponent_value
#verify_clean vent_phase_value
#verify_clean vent_phase_matches_source

end FormalRV.Audit.Gidney2025.BitAndValue
