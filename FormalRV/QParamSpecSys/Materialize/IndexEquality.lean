import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-!
# Certified cancellation in symbolic address comparisons

This module certifies cancellation for symbolic allocation-address comparisons. `Cancellation` is the
certificate (`Cancellation.sound`, `Cancellation.sub_sound`, `Cancellation.separated`), and `cancel`
computes one (`cancel_sound`, `cancel_indicator`). Only addition is cancellative without side conditions
over naturals: no rule cancels subtraction or a multiplication factor that could be zero
(`subtraction_not_cancellative`, `zero_factor_not_cancellative`). The certificate is valid for all
parameter and table valuations; the OCaml optimizer's corresponding rules are tested separately.
-/
namespace FormalRV.QParamSpecSys.IndexEquality
open FormalRV.QEC.Parametric
set_option autoImplicit false

inductive Cancellation : IdxExpr → IdxExpr → IdxExpr → IdxExpr → Prop where
  | unchanged (a b) : Cancellation a b a b
  | identical (a) : Cancellation a a (.lit 0) (.lit 0)
  | leftLeft {a b c d} (base) : Cancellation a b c d →
      Cancellation (.add base a) (.add base b) c d
  | leftRight {a b c d} (base) : Cancellation a b c d →
      Cancellation (.add base a) (.add b base) c d
  | rightLeft {a b c d} (base) : Cancellation a b c d →
      Cancellation (.add a base) (.add base b) c d
  | rightRight {a b c d} (base) : Cancellation a b c d →
      Cancellation (.add a base) (.add b base) c d
  | leftSelf {a c d} (base) : Cancellation a (.lit 0) c d →
      Cancellation (.add base a) base c d
  | rightSelf {a c d} (base) : Cancellation a (.lit 0) c d →
      Cancellation (.add a base) base c d
  | selfLeft {a c d} (base) : Cancellation (.lit 0) a c d →
      Cancellation base (.add base a) c d
  | selfRight {a c d} (base) : Cancellation (.lit 0) a c d →
      Cancellation base (.add a base) c d

theorem Cancellation.sound {a b c d : IdxExpr} (proof : Cancellation a b c d)
    (env : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) :
    (a.eval env tables = b.eval env tables) ↔ (c.eval env tables = d.eval env tables) := by
  induction proof <;> simp only [nexpr_eval] at * <;> omega

/-- The same cancellation is valid for interval separation, preserving truncated difference. -/
theorem Cancellation.sub_sound {a b c d : IdxExpr} (proof : Cancellation a b c d)
    (env : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) :
    a.eval env tables - b.eval env tables = c.eval env tables - d.eval env tables := by
  induction proof <;> simp only [nexpr_eval] at * <;> omega

/-- A positive reduced difference proves the original interval endpoints are separated. -/
theorem Cancellation.separated {a b c d : IdxExpr} (proof : Cancellation a b c d)
    (env : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv)
    (positive : 0 < c.eval env tables - d.eval env tables) :
    b.eval env tables < a.eval env tables := by
  have difference := proof.sub_sound env tables
  omega

structure Result (a b : IdxExpr) where
  left : IdxExpr
  right : IdxExpr
  proof : Cancellation a b left right

def cancelRight (recur : (a b : IdxExpr) → Result a b) (a b : IdxExpr) : Result a b :=
  match b with
  | .add x y =>
    if h : a = x then
      let next := recur (.lit 0) y
      ⟨next.left, next.right, by subst a; exact .selfLeft x next.proof⟩
    else if h : a = y then
      let next := recur (.lit 0) x
      ⟨next.left, next.right, by subst a; exact .selfRight y next.proof⟩
    else ⟨a, .add x y, .unchanged _ _⟩
  | b => ⟨a, b, .unchanged _ _⟩

def cancelSingle (recur : (a b : IdxExpr) → Result a b) (a b : IdxExpr) : Result a b :=
  match a with
  | .add x y =>
    if h : x = b then
      let next := recur y (.lit 0)
      ⟨next.left, next.right, by subst b; exact .leftSelf x next.proof⟩
    else if h : y = b then
      let next := recur x (.lit 0)
      ⟨next.left, next.right, by subst b; exact .rightSelf y next.proof⟩
    else cancelRight recur (.add x y) b
  | a => cancelRight recur a b

/-- Assemble a local equality-reduction proof. Fuel limits optimization only: exhausting it
returns the original comparison, so it cannot erase a resource or SSA obligation. -/
def cancel : (fuel : Nat) → (a b : IdxExpr) → Result a b
  | 0, a, b => ⟨a, b, .unchanged a b⟩
  | fuel + 1, a, b =>
    if same : a = b then
      ⟨.lit 0, .lit 0, by subst b; exact .identical a⟩
    else match a, b with
    | .add x y, .add u v =>
      if h : x = u then
        let next := cancel fuel y v
        ⟨next.left, next.right, by subst u; exact .leftLeft x next.proof⟩
      else if h : x = v then
        let next := cancel fuel y u
        ⟨next.left, next.right, by subst v; exact .leftRight x next.proof⟩
      else if h : y = u then
        let next := cancel fuel x v
        ⟨next.left, next.right, by subst u; exact .rightLeft y next.proof⟩
      else if h : y = v then
        let next := cancel fuel x u
        ⟨next.left, next.right, by subst v; exact .rightRight y next.proof⟩
      else cancelSingle (cancel fuel) (.add x y) (.add u v)
    | a, b => cancelSingle (cancel fuel) a b

theorem cancel_sound (fuel : Nat) (a b : IdxExpr) (env : String → Nat)
    (tables : FormalRV.Core.Symbolic.ArrEnv) :
    (a.eval env tables = b.eval env tables) ↔
      ((cancel fuel a b).left.eval env tables = (cancel fuel a b).right.eval env tables) :=
  (cancel fuel a b).proof.sound env tables

/-- The actual 0/1 predicate used for symbolic address aliasing. -/
def indicator (a b : Nat) : Nat := 1 - ((a - b) + (b - a))

theorem indicator_eq (a b : Nat) : indicator a b = if a = b then 1 else 0 := by
  unfold indicator
  split <;> omega

theorem cancel_indicator (fuel : Nat) (a b : IdxExpr) (env : String → Nat)
    (tables : FormalRV.Core.Symbolic.ArrEnv) :
    indicator (a.eval env tables) (b.eval env tables) =
      indicator ((cancel fuel a b).left.eval env tables)
        ((cancel fuel a b).right.eval env tables) := by
  simp only [indicator_eq, cancel_sound fuel a b env tables]

theorem subtraction_not_cancellative :
    ¬ ∀ a b c : Nat, a - c = b - c → a = b := by
  intro h
  have := h 0 1 1 (by decide)
  omega

theorem zero_factor_not_cancellative :
    ¬ ∀ a b c : Nat, c * a = c * b → a = b := by
  intro h
  have := h 0 1 0 (by decide)
  omega

#verify_clean Cancellation.sound
#verify_clean Cancellation.sub_sound
#verify_clean Cancellation.separated
#verify_clean cancel_sound
#verify_clean cancel_indicator
#verify_clean subtraction_not_cancellative
#verify_clean zero_factor_not_cancellative
end FormalRV.QParamSpecSys.IndexEquality
