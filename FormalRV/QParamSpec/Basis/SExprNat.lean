/-
  FormalRV.QParamSpec.Basis.SExprNat — **`sexpr_nat`: the ℕ value of a spec expression, built
  mechanically from the `valN_*` bridge lemmas.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.4–3.5.  A goal

      SExpr.evalF de fuel c e = ((t : ℕ) : ℂ)

  with `e` a literal `SExpr` tree is closed by walking `e`: each arm applies the `valN_*` lemma of
  `Basis/Rail.lean` (`valN_lit`, `valN_var`, `valN_add`, `valN_mul`, `valN_sub`, `valN_pow`,
  `valN_mod`, `valN_fdiv`, `valN_shr`, `valN_xor`), a variable is read off a hypothesis
  `hv : ∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)` or `h : c.lookupVar "s" = ((n : ℕ) : ℂ)`, the
  side conditions of the monus and remainder arms (`y ≤ x`, `0 < y`) become goals that
  `assumption`, `omega` or `nexpr_prep; omega` try first, and the ℕ identity between the value
  the tree denotes and the `t` the goal states is closed by `nexpr_eq` (then `omega`).  What the
  tactic cannot close is left as a goal, never assumed.

  This is the seven-deep `valN` term tree of `Audit/Gidney2025/Resource/Logical/Gadgets/OnePrime.lean:705-740`
  written by a program instead of by hand.  A `define` application (`SExpr.app`) is NOT unfolded
  here: that is `evalF_app_any` plus the body lookup, as the lane already does; `sexpr_nat`
  takes over once the body is a literal.

  ★ ADDITIVE.  Nothing in `Rail.lean` changes; the lemmas are consumed by name (§2.8, G1).
-/
import Lean
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Core.Symbolic.Tactics

namespace FormalRV.QParamSpec.BasisRail

open Lean Meta Elab Tactic
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Symbolic.Tactic (fnArgs)

/-- The evaluator's three fixed arguments. -/
structure EvalCtx where
  de : Expr
  fuel : Expr
  c : Expr

/-- A value: the ℕ term and the proof `SExpr.evalF de fuel c e = (nat : ℂ)`. -/
structure Val where
  nat : Expr
  proof : Expr

/-- Side goals the walk could not close by itself. -/
abbrev WalkM := StateRefT (Array MVarId) TacticM

/-- The ℕ term inside the right-hand cast of a proof's statement. -/
def natOfProof (proof : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType proof)
  match fnArgs ty with
  | (``Eq, #[_, _, rhs]) =>
      match fnArgs rhs with
      | (``Nat.cast, #[_, _, n]) => return n
      | _ => throwError "sexpr_nat: bridge lemma without a natural cast{indentExpr ty}"
  | _ => throwError "sexpr_nat: bridge lemma is not an equation{indentExpr ty}"

/-- Run `tac` on `g`; `true` iff it closed the goal, and nothing changes otherwise. -/
def tryCloseWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    setGoals [g]
    evalTactic tac
    if (← getGoals).isEmpty then
      return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- The side-condition strategy. -/
def tryClose (g : MVarId) : TacticM Bool := do
  tryCloseWith g (← `(tactic| first | assumption | omega | (nexpr_prep; omega)))

/-- A side condition: try to close it now, else keep it. -/
def sideGoal (ty : Expr) : WalkM Expr := do
  let g ← mkFreshExprMVar ty
  unless ← tryClose g.mvarId! do
    modify (·.push g.mvarId!)
  return g

/-- The hypothesis that gives a variable its ℕ value. -/
def lookupVarHyp (X : EvalCtx) (s : Expr) : MetaM (Expr × Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    -- `∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)`
    if ty.isForall then
      let body := ty.bindingBody!.instantiate1 s
      match fnArgs body with
      | (``Eq, #[_, lhs, rhs]) =>
          match fnArgs lhs, fnArgs rhs with
          | (``Ctx.lookupVar, #[c', s']), (``Nat.cast, #[_, _, n]) =>
              if (← isDefEq c' X.c) && (← isDefEq s' s) then
                return (n, mkApp (mkFVar decl.fvarId) s)
          | _, _ => pure ()
      | _ => pure ()
    else
      match fnArgs ty with
      | (``Eq, #[_, lhs, rhs]) =>
          match fnArgs lhs, fnArgs rhs with
          | (``Ctx.lookupVar, #[c', s']), (``Nat.cast, #[_, _, n]) =>
              if (← isDefEq c' X.c) && (← isDefEq s' s) then
                return (n, mkFVar decl.fvarId)
          | _, _ => pure ()
      | _ => pure ()
  throwError "sexpr_nat: no hypothesis gives `c.lookupVar {s}` a natural value (expected `∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)` or `c.lookupVar {s} = ((n : ℕ) : ℂ)`)"

/-- Walk the literal and build the value. -/
partial def walk (X : EvalCtx) (e : Expr) : WalkM Val := do
  let e ← instantiateMVars e
  let args := #[X.de, X.fuel, X.c]
  let bin (lem : Name) (a b : Expr) (side? : Option (Expr → Expr → MetaM Expr)) : WalkM Val := do
    let va ← walk X a
    let vb ← walk X b
    let base := mkAppN (mkConst lem) (args ++ #[a, b, va.nat, vb.nat, va.proof, vb.proof])
    let proof ← match side? with
      | none => pure base
      | some mk => do
          let h ← sideGoal (← mk va.nat vb.nat)
          pure (mkApp base h)
    return { nat := ← natOfProof proof, proof }
  match fnArgs e with
  | (``SExpr.lit, #[n]) =>
      let proof := mkAppN (mkConst ``valN_lit) (args ++ #[n])
      return { nat := n, proof }
  | (``SExpr.var, #[s]) =>
      let (n, h) ← lookupVarHyp X s
      let proof := mkAppN (mkConst ``valN_var) (args ++ #[s, n, h])
      return { nat := n, proof }
  | (``SExpr.add, #[a, b]) => bin ``valN_add a b none
  | (``SExpr.mul, #[a, b]) => bin ``valN_mul a b none
  | (``SExpr.pow, #[a, b]) => bin ``valN_pow a b none
  | (``SExpr.shr, #[a, b]) => bin ``valN_shr a b none
  | (``SExpr.xor, #[a, b]) => bin ``valN_xor a b none
  | (``SExpr.sub, #[a, b]) => bin ``valN_sub a b (some fun x y => mkAppM ``LE.le #[y, x])
  | (``SExpr.mod, #[a, b]) => bin ``valN_mod a b (some fun _ y => mkAppM ``LT.lt #[mkNatLit 0, y])
  | (``SExpr.fdiv, #[a, b]) => bin ``valN_fdiv a b (some fun _ y => mkAppM ``LT.lt #[mkNatLit 0, y])
  | _ => throwError "sexpr_nat: unsupported spec expression node{indentExpr e}\n(supported: lit var add mul pow shr xor sub mod fdiv; unfold a `define` with `evalF_app_any` first)"

/-- `sexpr_nat`: close `SExpr.evalF de fuel c e = ((t : ℕ) : ℂ)` for a literal `e`. -/
elab "sexpr_nat" : tactic => withMainContext do
  let goal ← getMainGoal
  let rest := (← getGoals).drop 1
  let tgt := (← instantiateMVars (← goal.getType)).consumeMData
  let some (_, lhs, rhs) := tgt.eq?
    | throwError "sexpr_nat: expected `SExpr.evalF de fuel c e = ((t : ℕ) : ℂ)`, got{indentExpr tgt}"
  let (``SExpr.evalF, #[de, fuel, c, e]) := fnArgs lhs
    | throwError "sexpr_nat: the left-hand side is not `SExpr.evalF de fuel c e`{indentExpr lhs}"
  let (``Nat.cast, #[R, inst, t]) := fnArgs rhs
    | throwError "sexpr_nat: the right-hand side is not a natural cast `((t : ℕ) : ℂ)`{indentExpr rhs}"
  let X : EvalCtx := { de, fuel, c }
  let (v, sides) ← (walk X e).run #[]
  -- the value the tree denotes against the value the goal states
  let castFn := mkApp2 (mkConst ``Nat.cast rhs.getAppFn.constLevels!) R inst
  let mut sides := sides
  let mut proof := v.proof
  unless ← isDefEq v.nat t do
    let eqGoal ← mkFreshExprMVar (← mkEq v.nat t)
    let closed ← tryCloseWith eqGoal.mvarId!
      (← `(tactic| first | nexpr_eq | omega | (nexpr_prep; omega)))
    unless closed do
      sides := sides.push eqGoal.mvarId!
    proof ← mkEqTrans v.proof (← mkCongrArg castFn eqGoal)
  unless ← isDefEq (← inferType proof) tgt do
    throwError "sexpr_nat: the assembled proof does not match the goal (internal){indentExpr (← inferType proof)}"
  goal.assign proof
  let remaining ← (sides.toList ++ rest).filterM fun g => return !(← g.isAssigned)
  let open' ← (← getGoals).filterM fun g => return !(← g.isAssigned)
  setGoals ((remaining ++ open').eraseDups)

end FormalRV.QParamSpec.BasisRail
