import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogValues

/-! Evaluate the actual lookup1 recurrence as a finite sum modulo 2^D.
The subtraction is interpreted only after proving its natural-number bound. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Lookup
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs evalF_iteCmp_any gBit_app_value)
open HoareDlogValues HoareDlogTables

def delta (T : Tables) (p mx my D i k : Nat) : Nat :=
  dAtN T p mx my i k + 2 ^ D - dPrevN T p mx my i k % 2 ^ D

def lookupSum (T : Tables) (b p mx my D w i j a : Nat) : Nat :=
  ∑ k ∈ Finset.range b, if a.testBit k then delta T p mx my D i (j * w + k) else 0

private def args (B P M D W I J A : SExpr) : List SExpr := [B, P, M, D, W, I, J, A]
private def prev : SExpr := .sub (.var "b") (.lit 1)
private def position : SExpr := .add (.mul (.var "j") (.var "wW")) prev
private def power : SExpr := .pow (.lit 2) (.var "DW")
private def recursiveArgs : List SExpr :=
  args prev (.var "nP") (.var "mxW") (.var "DW") (.var "wW")
    (.var "i") (.var "j") (.var "addr")
private def deltaExpr : SExpr := .sub
  (.add (.app "dAtEH" [.var "nP", .var "mxW", .var "i", position]) power)
  (.mod (.app "dPrevEH" [.var "nP", .var "mxW", .var "i", position]) power)

private theorem lookup_shape : gDefs.find? (fun q ↦ q.1 == "lk1") =
    some ("lk1", ⟨["b", "nP", "mxW", "DW", "wW", "i", "j", "addr"], [],
      .iteCmp .eq (.var "b") (.lit 0) (.lit 0)
        (.iteCmp .eq (.app "bit" [.var "addr", prev]) (.lit 1)
          (.mod (.add (.app "lk1" recursiveArgs) deltaExpr) power)
          (.app "lk1" recursiveArgs))⟩) := rfl

/-- The source lookup accumulates precisely the selected current-minus-previous
table entries. Its modulus is the reversible accumulator width. -/
theorem lk1_app_value (b F : Nat) (c : Ctx) (B P M D W I J A : SExpr)
    (p mx d w i j a : Nat) (T : Tables) (hT : T.At c) (my : Nat)
    (hmx : c.lookupVar "mx" = (mx : ℂ)) (hmy : c.lookupVar "my" = (my : ℂ))
    (hB : SExpr.evalF gDefs (F + b + 5) c B = (b : ℂ))
    (hP : SExpr.evalF gDefs (F + b + 5) c P = (p : ℂ))
    (hM : SExpr.evalF gDefs (F + b + 5) c M = (mx : ℂ))
    (hD : SExpr.evalF gDefs (F + b + 5) c D = (d : ℂ))
    (hW : SExpr.evalF gDefs (F + b + 5) c W = (w : ℂ))
    (hI : SExpr.evalF gDefs (F + b + 5) c I = (i : ℂ))
    (hJ : SExpr.evalF gDefs (F + b + 5) c J = (j : ℂ))
    (hA : SExpr.evalF gDefs (F + b + 5) c A = (a : ℂ))
    : SExpr.evalF gDefs (F + b + 6) c (.app "lk1" (args B P M D W I J A)) =
      ((lookupSum T b p mx my d w i j a % 2 ^ d : Nat) : ℂ) := by
  induction b generalizing F c B P M D W I J A with
  | zero =>
    rw [evalF_app_any gDefs (F + 0 + 5) c "lk1" "lk1" _ _ lookup_shape]
    simp only [args, List.map_cons, List.map_nil, hB, hP, hM, hD, hW, hI, hJ, hA]
    rw [evalF_iteCmp_any, evalF_var_any, evalF_lit_any]
    norm_num [Ctx.lookupVar, cmpHolds, evalF_lit_any, lookupSum]
  | succ b ih =>
    rw [evalF_app_any gDefs (F + (b + 1) + 5) c "lk1" "lk1" _ _ lookup_shape]
    simp only [args, List.map_cons, List.map_nil, hB, hP, hM, hD, hW, hI, hJ, hA]
    let cc : Ctx := { c with vars :=
      [("b", ((b + 1 : Nat) : ℂ)), ("nP", (p : ℂ)), ("mxW", (mx : ℂ)), ("DW", (d : ℂ)),
        ("wW", (w : ℂ)), ("i", (i : ℂ)), ("j", (j : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
    change SExpr.evalF gDefs (F + b + 6) cc _ = _
    have vB (f : Nat) : SExpr.evalF gDefs f cc (.var "b") = ((b + 1 : Nat) : ℂ) := by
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
    have vJ (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vA (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vprev (f : Nat) : SExpr.evalF gDefs f cc prev = (b : ℂ) := by
      simpa only [Nat.add_sub_cancel] using
        valN_sub gDefs f cc _ _ (b + 1) 1 (vB f) (valN_lit _ _ _ _) (by omega)
    have vpos (f : Nat) : SExpr.evalF gDefs f cc position = ((j * w + b : Nat) : ℂ) :=
      valN_add _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (vJ f) (vW f)) (vprev f)
    have vpow (f : Nat) : SExpr.evalF gDefs f cc power = ((2 ^ d : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 d (valN_lit _ _ _ _) (vD f)
    have cmx : cc.lookupVar "mx" = (mx : ℂ) := by simpa [cc, Ctx.lookupVar] using hmx
    have cmy : cc.lookupVar "my" = (my : ℂ) := by simpa [cc, Ctx.lookupVar] using hmy
    have hrec := ih F cc prev (.var "nP") (.var "mxW") (.var "DW") (.var "wW")
      (.var "i") (.var "j") (.var "addr") hT cmx cmy (vprev _) (vP _) (vM _) (vD _)
      (vW _) (vI _) (vJ _) (vA _)
    have hnow := dAtEH_app_value (F + b + 2) cc _ _ _ _ p mx i (j * w + b) T hT my cmx cmy
      (vP _) (vM _) (vI _) (vpos _)
    have hprev := dPrevEH_app_value (F + b + 1) cc _ _ _ _ p mx i (j * w + b) T hT my cmx cmy
      (vP _) (vM _) (vI _) (vpos _)
    have hdelta : SExpr.evalF gDefs (F + b + 6) cc deltaExpr =
        (delta T p mx my d i (j * w + b) : ℂ) :=
      valN_sub _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _ hnow (vpow _))
        (valN_mod _ _ _ _ _ _ _ hprev (vpow _) (Nat.two_pow_pos _))
        (by have := Nat.mod_lt (dPrevN T p mx my i (j * w + b)) (Nat.two_pow_pos d); omega)
    have hbit := gBit_app_value (F + b + 5) cc _ _ a b (vA _) (vprev _)
    rw [evalF_iteCmp_any, vB, evalF_lit_any]
    have hcond : cmpHolds .eq ((b + 1 : Nat) : ℂ) (0 : ℂ) = false := by
      simp only [cmpHolds, decide_eq_false_iff_not]
      exact_mod_cast Nat.succ_ne_zero b
    simp only [Nat.cast_zero, hcond, Bool.false_eq_true, ↓reduceIte]
    rw [evalF_iteCmp_any, hbit, evalF_lit_any]
    cases hb : a.testBit b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Nat.cast_one,
        cmpHolds, zero_ne_one, decide_false]
      simpa only [lookupSum, Finset.sum_range_succ, hb, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] using hrec
    | true =>
      simp only [↓reduceIte, Nat.cast_one, cmpHolds, decide_true]
      have hval := valN_mod gDefs (F + b + 6) cc _ _
        (lookupSum T b p mx my d w i j a % 2 ^ d + delta T p mx my d i (j * w + b)) (2 ^ d)
        (valN_add _ _ _ _ _ _ _ hrec hdelta) (vpow _) (Nat.two_pow_pos _)
      simpa only [lookupSum, Finset.sum_range_succ, hb, ↓reduceIte,
        Nat.mod_add_mod] using hval

/-- The source wrapper selects exactly w bits of its lookup address. -/
theorem lookup1_app_value (F : Nat) (c : Ctx) (P M D W I J A : SExpr)
    (p mx d w i j a : Nat) (T : Tables) (hT : T.At c) (my : Nat)
    (hmx : c.lookupVar "mx" = (mx : ℂ)) (hmy : c.lookupVar "my" = (my : ℂ))
    (hP : SExpr.evalF gDefs (F + w + 6) c P = (p : ℂ))
    (hM : SExpr.evalF gDefs (F + w + 6) c M = (mx : ℂ))
    (hD : SExpr.evalF gDefs (F + w + 6) c D = (d : ℂ))
    (hW : SExpr.evalF gDefs (F + w + 6) c W = (w : ℂ))
    (hI : SExpr.evalF gDefs (F + w + 6) c I = (i : ℂ))
    (hJ : SExpr.evalF gDefs (F + w + 6) c J = (j : ℂ))
    (hA : SExpr.evalF gDefs (F + w + 6) c A = (a : ℂ))
    : SExpr.evalF gDefs (F + w + 7) c (.app "lookup1" [P, M, D, W, I, J, A]) =
      ((lookupSum T w p mx my d w i j a % 2 ^ d : Nat) : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "lookup1") =
      some ("lookup1", ⟨["nP", "mxW", "DW", "wW", "i", "j", "addr"], [],
        .app "lk1" [.var "wW", .var "nP", .var "mxW", .var "DW", .var "wW",
          .var "i", .var "j", .var "addr"]⟩) := rfl
  rw [evalF_app_any gDefs (F + w + 6) c "lookup1" "lookup1" _ _ hd]
  simp only [List.map_cons, List.map_nil, hP, hM, hD, hW, hI, hJ, hA]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("mxW", (mx : ℂ)), ("DW", (d : ℂ)),
    ("wW", (w : ℂ)), ("i", (i : ℂ)), ("j", (j : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + w + 6) cc _ = _
  apply lk1_app_value w F cc _ _ _ _ _ _ _ _ p mx d w i j a T hT my
    (by simpa [cc, Ctx.lookupVar] using hmx) (by simpa [cc, Ctx.lookupVar] using hmy) <;>
    simp [cc, evalF_var_any, Ctx.lookupVar]

#verify_clean lookup1_app_value
#verify_clean lk1_app_value
end FormalRV.Audit.Gidney2025.HoareLoop1Lookup
