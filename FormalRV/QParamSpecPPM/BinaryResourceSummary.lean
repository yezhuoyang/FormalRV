import FormalRV.QParamSpecPPM.ResourceFunctionComposition

/-! Closed resource summaries for binary recursion. The scalar rule also applies to real
approximation budgets: it does not round them or force them to zero. Only expression
evaluation is proved here; clients must connect the recurrence to the actual program. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BinaryResourceSummary

open FormalRV.QParamSpec.QParamSpec
open ResourceExpressions ResourceUsage

/-- One leaf contribution per address and one node contribution per internal tree node. -/
def expression (depth leaf node : SExpr) : SExpr :=
  .add (.mul leaf (.pow (.lit 2) depth))
    (.mul node (.sub (.pow (.lit 2) depth) (.lit 1)))

def cost (leaf node : Cost) (d : Nat) : Cost :=
  ⟨leaf.meas * 2^d + node.meas * (2^d-1),
    leaf.frame * 2^d + node.frame * (2^d-1),
    leaf.magicT * 2^d + node.magicT * (2^d-1)⟩

def counts (depth : SExpr) (leaf node : Counts) : Counts :=
  ⟨expression depth leaf.meas node.meas, expression depth leaf.frame node.frame,
    expression depth leaf.magicT node.magicT, expression depth leaf.synthEps node.synthEps⟩

theorem expression_value (de : DefEnv) (fuel : Nat) (context : Ctx)
    (depth leaf node : SExpr) (d : Nat) (l n : ℂ)
    (hd : SExpr.evalF de fuel context depth = (d : ℂ))
    (hl : SExpr.evalF de fuel context leaf = l)
    (hn : SExpr.evalF de fuel context node = n) :
    SExpr.evalF de fuel context (expression depth leaf node) =
      l * (2 : ℂ)^d + n * ((2 : ℂ)^d - 1) := by
  simp only [expression, evalF_add_any, evalF_mul_any, evalF_sub_any, evalF_pow_any,
    evalF_lit_any, hd, hl, hn, toI_natCast, zpow_natCast, Nat.cast_ofNat, Nat.cast_one]

theorem expression_natural (de : DefEnv) (fuel : Nat) (context : Ctx)
    (depth leaf node : SExpr) (d l n : Nat)
    (hd : SExpr.evalF de fuel context depth = (d : ℂ))
    (hl : SExpr.evalF de fuel context leaf = (l : ℂ))
    (hn : SExpr.evalF de fuel context node = (n : ℂ)) :
    SExpr.evalF de fuel context (expression depth leaf node) =
      ((l * 2^d + n * (2^d-1) : Nat) : ℂ) := by
  rw [expression_value de fuel context depth leaf node d l n hd hl hn]
  have hp : 1 ≤ 2^d := Nat.one_le_pow d 2 (by omega)
  push_cast [Nat.cast_sub hp]
  rfl

/-- The four fields compose together; zero synthesis error is used only when supplied
by both input certificates. `expression_value` handles nonzero errors separately. -/
theorem counts_value (de : DefEnv) (fuel : Nat) (context : Ctx) (depth : SExpr)
    (leaf node : Counts) (d : Nat) (l n : Cost)
    (hd : SExpr.evalF de fuel context depth = (d : ℂ))
    (hl : leaf.Value de fuel context l) (hn : node.Value de fuel context n) :
    (counts depth leaf node).Value de fuel context (cost l n d) := by
  refine ⟨expression_natural de fuel context depth leaf.meas node.meas d l.meas n.meas
      hd hl.1 hn.1,
    expression_natural de fuel context depth leaf.frame node.frame d l.frame n.frame
      hd hl.2.1 hn.2.1,
    expression_natural de fuel context depth leaf.magicT node.magicT d l.magicT n.magicT
      hd hl.2.2.1 hn.2.2.1, ?_⟩
  change SExpr.evalF de fuel context (expression depth leaf.synthEps node.synthEps) = 0
  rw [expression_value de fuel context depth leaf.synthEps node.synthEps d 0 0
    hd hl.2.2.2 hn.2.2.2]
  simp

/-- A proved scalar recurrence has this unique closed form, including complex-valued
expressions and real-valued error budgets. No program semantics are assumed by this lemma. -/
theorem recurrence_unique (f : Nat → ℂ) (leaf node : ℂ)
    (base : f 0 = leaf) (step : ∀ d, f (d+1) = node + 2*f d) (d : Nat) :
    f d = leaf * 2^d + node * (2^d-1) := by
  induction d with
  | zero => simpa using base
  | succ d ih => rw [step, ih, pow_succ]; ring

theorem error_nonnegative (leaf node : ℝ) (hl : 0 ≤ leaf) (hn : 0 ≤ node) (d : Nat) :
    0 ≤ leaf * 2^d + node * (2^d-1) := by
  have hp : (1 : ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  exact add_nonneg (mul_nonneg hl (pow_nonneg (by norm_num) d))
    (mul_nonneg hn (sub_nonneg.mpr hp))

def linearLeaf (width : SExpr) (coefficients : Cost) : Counts :=
  ⟨.mul (.lit coefficients.meas) width, .mul (.lit coefficients.frame) width,
    .mul (.lit coefficients.magicT) width, .lit 0⟩

def linearCost (coefficients : Cost) (width : Nat) : Cost :=
  ⟨coefficients.meas * width, coefficients.frame * width, coefficients.magicT * width⟩

def literal (c : Cost) : Counts := ⟨.lit c.meas, .lit c.frame, .lit c.magicT, .lit 0⟩

def linearSummary (depth width : SExpr) (leaf node : Cost) : Counts :=
  counts depth (linearLeaf width leaf) (literal node)

theorem linearLeaf_value (de : DefEnv) (fuel : Nat) (context : Ctx) (width : SExpr)
    (coefficients : Cost) (W : Nat) (hw : SExpr.evalF de fuel context width = (W : ℂ)) :
    (linearLeaf width coefficients).Value de fuel context (linearCost coefficients W) := by
  simp [linearLeaf, linearCost, Counts.Value, evalF_mul_any, evalF_lit_any, hw]

theorem literal_value (de : DefEnv) (fuel : Nat) (context : Ctx) (c : Cost) :
    (literal c).Value de fuel context c := by
  simp [literal, Counts.Value, evalF_lit_any]

/-- A natural depth and width suffice; all other context values and the function environment
remain arbitrary, and no specification-function fuel is consumed by the summary body. -/
theorem linearSummary_value (de : DefEnv) (fuel : Nat) (context : Ctx)
    (depth width : SExpr) (leaf node : Cost) (d W : Nat)
    (hd : SExpr.evalF de fuel context depth = (d : ℂ))
    (hw : SExpr.evalF de fuel context width = (W : ℂ)) :
    (linearSummary depth width leaf node).Value de fuel context
      (cost (linearCost leaf W) node d) :=
  counts_value de fuel context depth _ _ d _ _ hd
    (linearLeaf_value de fuel context width leaf W hw) (literal_value de fuel context node)

#verify_clean expression_value
#verify_clean expression_natural
#verify_clean counts_value
#verify_clean recurrence_unique
#verify_clean error_nonnegative
#verify_clean linearLeaf_value
#verify_clean literal_value
#verify_clean linearSummary_value

end FormalRV.QParamSpecPPM.BinaryResourceSummary
