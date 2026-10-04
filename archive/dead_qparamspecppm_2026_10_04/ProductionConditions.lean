import FormalRV.QParamSpecPPM.ProductionFrontendSpec
import Lean.Meta.Reduce
import Lean.Meta.CollectFVars
import Lean.Elab.Tactic

/-! Reduce a generated condition before using arithmetic tactics. Weak-head evaluation
projects away unused compiler-library fields and proof terms before recursively reducing
the remaining syntax/scalar checks. The replacement is definitionally equal and the final
proof is checked by Lean's kernel; no native decision procedure certifies a proposition. -/

namespace FormalRV.QParamSpecPPM.ProductionConditions

open Lean Meta Elab Tactic

private def isConditions (target : Expr) : Bool :=
  target.getAppFn.isConstOf ``ProductionDraft.Draft.conditions ||
    target.getAppFn.constName?.any (fun name ↦
      name.toString == "FormalRV.QParamSpecPPM.CitedCallDraft.Draft.conditions" ||
      name.toString == "FormalRV.QParamSpecPPM.CitedBackwardDraft.Draft.conditions" ||
      name.toString == "FormalRV.QParamSpecPPM.CitedPacketDraft.Draft.conditions")

elab "qppm_reduce_conditions" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  unless isConditions target do
    throwError "qppm_reduce_conditions expects a generated Draft.conditions goal"
  let reduced ← withTransparency .all <| reduce target false false true
  replaceMainGoal [← goal.replaceTargetDefEq reduced]

elab "qppm_reduce_conditions" " at " name:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let fvar ← getFVarId name
  let target ← inferType (mkFVar fvar)
  unless isConditions target do
    throwError "qppm_reduce_conditions expects a generated Draft.conditions hypothesis"
  let reduced ← withTransparency .all <| reduce target false false true
  replaceMainGoal [← goal.replaceLocalDeclDefEq fvar reduced]

/-- Recover the proposition and its exact decision procedure from a reduced Boolean check.
Keeping the original instance avoids asking typeclass search to reconstruct a reduced type. -/
elab "qppm_decide_true" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnf (← goal.getType)
  unless target.isAppOfArity ``Eq 3 do
    throwError "qppm_decide_true expects a Boolean equality, got {target}"
  let raw := target.getAppArgs[1]!.consumeMData.headBeta
  -- Preserve the proposition before reducing a compound decision into nested Boolean cases.
  let lhs ← if raw.isAppOfArity ``Decidable.rec 5 then pure raw else whnf raw
  unless lhs.isAppOfArity ``Decidable.rec 5 do
    throwError "qppm_decide_true expects a reduced decision expression, got {lhs}"
  let args := lhs.getAppArgs
  let rule := mkAppN (mkConst ``decide_eq_true) #[args[0]!, args[4]!]
  let saved ← saveState
  try
    replaceMainGoal (← goal.apply rule)
  catch _ =>
    saved.restore
    -- Kernel conversion handles fully reduced decision instances that elaborator unification
    -- cannot reconstruct. The auxiliary implication is checked before it can solve a goal.
    let bridge ← withLocalDeclD `accepted args[0]! fun accepted => do
      let bridgeType ← mkForallFVars #[accepted] target
      let bridgeProof ← mkLambdaFVars #[accepted] (mkApp rule accepted)
      let used ← (collectFVars {} bridgeType).addDependencies
      let vars := (← getLCtx).getFVarIds.filter used.fvarSet.contains |>.map mkFVar
      let closedType ← mkForallFVars vars bridgeType
      let closedProof ← mkLambdaFVars vars bridgeProof
      let levels := (collectLevelParams {} closedType).params.toList
      let name ← withOptions (Elab.async.set · false) do
        mkAuxLemma levels closedType closedProof
      pure (mkAppN (mkConst name (levels.map .param)) vars)
    replaceMainGoal (← goal.apply bridge)

/-- Split a reduced Boolean conjunction without reconstructing either child's decision
instance. This is needed for merged runs containing several parameterized gate checks. -/
elab "qppm_and_true" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnf (← goal.getType)
  unless target.isAppOfArity ``Eq 3 do
    throwError "qppm_and_true expects a Boolean equality"
  let lhs ← whnf target.getAppArgs[1]!
  unless lhs.isAppOfArity ``Bool.rec 4 do
    throwError "qppm_and_true expects a reduced Boolean conjunction"
  let args := lhs.getAppArgs
  let conjunction := mkApp2 (mkConst ``Bool.and) args[3]! args[2]!
  let restored ← mkAppM ``Eq #[conjunction, mkConst ``Bool.true]
  replaceMainGoal [← goal.replaceTargetDefEq restored]
  evalTactic (← `(tactic| apply Bool.and_eq_true_iff.mpr; constructor))

/-! ## ★ The discharge, packaged

Twenty-one files in this lane hand-rolled the same skeleton after `qppm_reduce_conditions`:
split every conjunction and binder, then close each leaf by `rfl`, by `decide`, by arithmetic
over the caller's own context definitions, or by recovering a reduced Boolean gate check. Only
the last of those varies between programs — which definitions to unfold — so that is the one
argument.

⚠ This is a packaging of what those files already do, not a stronger tactic. A goal the old
skeleton could not close, this one cannot either; the point is that a new program costs one line
instead of six, and that an improvement to the skeleton reaches every caller at once. -/

/-- Discharge a generated `Draft.conditions` goal. Pass the program's own definitions, as in
`qppm_discharge_conditions [parameters, context]`. -/
syntax "qppm_discharge_conditions" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| qppm_discharge_conditions) =>
      `(tactic| qppm_discharge_conditions [])

macro_rules
  | `(tactic| qppm_discharge_conditions [$ts,*]) =>
      `(tactic|
          (qppm_reduce_conditions
           repeat' first | apply And.intro | intro
           all_goals first
             | rfl
             | decide
             | (solve |
                 simp [$ts,*, nexpr_eval] at * <;> omega)
             -- Expose the proposition before simplifying its environment. Loop bounds and
             -- gate operands then share the same natural-number expressions for arithmetic.
             | (qppm_decide_true
                solve |
                  simp [$ts,*, nexpr_eval] at * <;> omega)
             | (qppm_decide_true
                first | rfl | decide | (change Nat.succ _ ≤ _; omega) | omega)
             -- a merged run reduces to a CONJUNCTION of gate checks
             | (qppm_and_true
                all_goals
                  (qppm_decide_true
                   first | (change Nat.succ _ ≤ _; omega) | omega))
             -- Larger merged runs contain nested Boolean checks and compound decisions.
             | (solve |
                 repeat' first | qppm_and_true | qppm_decide_true | apply And.intro
                 all_goals first
                   | rfl
                   | decide
                   | (simp [$ts,*, nexpr_eval] at * <;> omega)
                   | omega)
             -- Retain the narrow-hypothesis fallback for older leaf shapes. The earlier
             -- proposition-first branch also covers the loop and branch specification examples.
             | (rename_i k hk
                simp [$ts,*, nexpr_eval] at hk
                qppm_decide_true
                first | (change Nat.succ _ ≤ _; omega) | omega)))

end FormalRV.QParamSpecPPM.ProductionConditions
