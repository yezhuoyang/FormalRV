import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion
import Lean.Elab.Tactic

/-!
# Composition rules for the source-completion checker

This module gives small composition rules for the source-completion checker, `sequence`, `call` and
`loop`, and the tactic `completion_by_parts` that applies them. These prove the checker's original
Boolean obligation; they do not replace source admission by an assumed deadline, discard call
boundaries, or change its guarded boundary.
-/
namespace FormalRV.QParamSpecSys.CompletionAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceCompletion

theorem sequence (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (fuel : Nat) (locals : Bindings) (active : List String)
    (offset : Nat) (a b : SysProg) (deadline : Nat)
    (left : check timing gadgets globals fields fuel locals active offset a deadline = true)
    (right : check timing gadgets globals fields fuel locals active offset b deadline = true) :
    check timing gadgets globals fields (fuel + 1) locals active offset (.seq a b) deadline =
    true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

theorem call (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (fuel : Nat) (locals : Bindings) (active : List String)
    (offset : Nat) (name : String) (args : List IdxExpr) (time : Time) (deadline : Nat)
    (gadget : SysGadget) (budget : AuthoredResourceSpec.Budget)
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (header : (args.length == gadget.formals.length && args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value &&
      exprClosed (arguments globals locals gadget args ++ globals) gadget.span.value &&
      decide (start globals locals offset time + span globals locals gadget args ≤ deadline ∧
        span globals locals gadget args ≤ budget.runtimeNs)) = true)
    (body : check timing gadgets globals fields fuel (arguments globals locals gadget args)
      (name :: active) (start globals locals offset time) gadget.body
      (start globals locals offset time + span globals locals gadget args) = true) :
    check timing gadgets globals fields (fuel + 1) locals active offset
      (.call name args time) deadline = true := by
  simp only [check, fresh, Bool.false_eq_true, ↓reduceIte, found, named]
  exact Bool.and_eq_true_iff.mpr ⟨header, body⟩

theorem loop (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (fuel : Nat) (locals : Bindings) (active : List String)
    (offset : Nat) (binder : String) (lo hi : IdxExpr) (period : Time) (body : SysProg)
    (deadline : Nat)
    (header : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
      exprClosed (locals ++ globals) period.value) = true)
    (trips : (List.range (hi.eval (envOf (locals ++ globals)) -
      lo.eval (envOf (locals ++ globals)))).all (fun j ↦
        check timing gadgets globals fields fuel
          ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals) active
          (offset + j * period.toNs (envOf (locals ++ globals))) body deadline) = true) :
    check timing gadgets globals fields (fuel + 1) locals active offset
      (.forRange binder lo hi period body) deadline = true :=
  Bool.and_eq_true_iff.mpr ⟨header, trips⟩

theorem all_cons {α : Type} (x : α) (xs : List α) (predicate : α → Bool)
    (head : predicate x = true) (tail : xs.all predicate = true) :
    (x :: xs).all predicate = true := Bool.and_eq_true_iff.mpr ⟨head, tail⟩

def selectedGadget (gadgets : List SysGadget) (name : String) : Option SysGadget :=
  gadgets.find? (fun gadget ↦ gadget.name == name)

def selectedBudget (fields : List (String × Nat)) (name : String) :
    Option AuthoredResourceSpec.Budget := AuthoredResourceSpec.readBudget fields (name ++ "_")

open Lean Meta Elab Tactic

private def atomic (goal : MVarId) : TacticM Unit := goal.withContext do
  setGoals [goal]
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  unless (← getGoals).isEmpty do throwError "completion leaf has unsolved obligations"

private def someValue (expression : Expr) : MetaM Expr := do
  let value ← whnf expression
  unless value.isAppOfArity ``Option.some 2 do
    throwError "completion assembly: missing called gadget or named budget"
  return value.getAppArgs[1]!

  private def proveCore (goal : MVarId) : TacticM (List MVarId) :=
    goal.withContext do
      let target ← goal.getType
      unless target.isAppOfArity ``Eq 3 do atomic goal; return []
      let lhs := target.getAppArgs[1]!.headBeta
      if lhs.isAppOfArity ``SourceCompletion.check 10 then
        let args := lhs.getAppArgs
        let fuel ← whnf args[4]!
        let some remaining ← getNatValue? fuel
          | throwError "completion assembly needs concrete traversal fuel"
        if remaining == 0 then throwError "completion assembly: traversal fuel exhausted"
        let source ← whnf args[8]!
        let common := (args.extract 0 8).set! 4 (mkNatLit (remaining - 1))
        let rule? ← if source.isAppOfArity ``SysProg.seq 2 then do
            pure (some (mkAppN (mkConst ``sequence)
              (common ++ source.getAppArgs ++ #[args[9]!])) )
          else if source.isAppOfArity ``SysProg.call 3 then do
            let callArgs := source.getAppArgs
            let gadget ← someValue (mkApp2 (mkConst ``selectedGadget) args[1]! callArgs[0]!)
            let budget ← someValue (mkApp2 (mkConst ``selectedBudget) args[3]! callArgs[0]!)
            pure (some (mkAppN (mkConst ``call)
              (common ++ callArgs ++ #[args[9]!, gadget, budget])))
          else if source.isAppOfArity ``SysProg.forRange 5 then do
            pure (some (mkAppN (mkConst ``loop)
              (common ++ source.getAppArgs ++ #[args[9]!])) )
          else pure none
        if let some rule := rule? then
          return ← goal.apply rule
      else if lhs.isAppOfArity ``List.all 3 then
        let args := lhs.getAppArgs
        let values ← whnf args[1]!
        if values.isAppOfArity ``List.cons 3 then
          let pieces := values.getAppArgs
          let rule ← mkAppM ``all_cons #[pieces[1]!, pieces[2]!, args[2]!]
          return ← goal.apply rule
      atomic goal
      return []

private inductive Work where
  | visit (goal : MVarId) (depth : Nat)
  | core (goal : MVarId) (depth : Nat)
  | save (goal : MVarId) (target fresh : Expr)

private def provePart (goal : MVarId) (depth : Nat) : TacticM Unit := do
  -- The explicit work list avoids interpreter stack growth with source length.
  let mut work := [Work.visit goal depth]
  while !work.isEmpty do
    let step :: rest := work | throwError "completion work list unexpectedly empty"
    work := rest
    match step with
    | .visit current depth =>
        let next ← current.withContext do
          if depth % 32 == 0 then
            let target ← current.getType
            let fresh ← mkFreshExprMVar target
            pure [Work.core fresh.mvarId! depth, .save current target fresh]
          else pure [Work.core current depth]
        work := next ++ work
    | .core current depth =>
        let children ← proveCore current
        work := children.map (Work.visit · (depth + 1)) ++ work
    | .save current target fresh => current.withContext do
        let value ← instantiateMVars fresh
        unless !value.hasMVar do throwError "completion assembly contains unsolved proof inputs"
        -- The kernel checks each piece. Closure abstracts caller variables when
        -- necessary; the enclosing proof references the result without expansion.
        let saved ← mkAuxTheorem target value (kind? := some `completion_piece)
        current.assign saved

/-- `completion_by_parts` proves the completion bound of a source from proofs of its parts. -/
syntax "completion_by_parts" : tactic
elab_rules : tactic
  | `(tactic| completion_by_parts) => do
    let goal ← getMainGoal
    let pending := (← getGoals).drop 1
    provePart goal 0
    unless ← goal.isAssigned do throwError "source completion was not established"
    setGoals pending

#verify_clean sequence
#verify_clean call
#verify_clean loop
#verify_clean all_cons
end FormalRV.QParamSpecSys.CompletionAssembly
