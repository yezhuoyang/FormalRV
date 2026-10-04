import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceOwnership

/-! Optional ownership proof construction for a finite caller of primitive leaf gadgets.
Reuse the existing expansion theorem and `call_exposed` once per leaf, rather than constructing
an ownership proof for every internal primitive again. Whole-call footprints and sibling
exclusion are unchanged. This strategy is deliberately not a parametric loop assembler. -/
namespace FormalRV.QParamSpecSys.LeafOwnershipAssembly
open FormalRV.System.SysProg Materialize SourceOwnership
open Lean Meta Elab Tactic

private def prove (type : Expr) : TacticM Expr := do
  let goal ← mkFreshExprMVar type
  let pending ← getGoals
  setGoals [goal.mvarId!]
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  unless (← getGoals).isEmpty do throwError "leaf ownership prerequisite remains open"
  let value ← instantiateMVars goal
  setGoals pending
  mkAuxTheorem type value (kind? := some `leaf_ownership_check)

private def trueProof (expression : Expr) : TacticM Expr := do
  prove (← mkEq expression (mkConst ``Bool.true))

private def saveOps (ops : List SysOp) : TacticM Expr := do
  -- Candidate data only. The original expansion equation is proved below.
  let mut remaining := ops
  let mut parts : Array Expr := #[]
  while !remaining.isEmpty do
    let part ← mkAuxDefinitionFor (← mkAuxDeclName `leaf_operations)
      (toExpr (remaining.take 64))
    parts := parts.push part
    remaining := remaining.drop 64
  let mut result := toExpr ([] : List SysOp)
  for part in parts.reverse do
    result ← mkAppM ``List.append #[part, result]
  mkAuxDefinitionFor (← mkAuxDeclName `leaf_operations) result

private structure Context where
  timing : Expr
  gadgets : Expr
  globals : Expr
  locals : Expr
  active : Expr
  offset : Expr
  program : Expr
  fuel : Expr

private def Context.args (c : Context) : Array Expr :=
  #[c.timing, c.gadgets, c.globals, c.locals, c.active, c.offset]

private structure Built where
  regions : Expr
  exposed : Expr
  safe : Expr

private def primitiveSpine : SysProg → Bool
  | .skip | .op _ => true
  | .seq a b => primitiveSpine a && primitiveSpine b
  | _ => false

private def finish (regions exposed : Expr) : TacticM Built := do
  return ⟨regions, exposed, ← prove (mkApp (mkConst ``Safe) regions)⟩

private partial def assemble (c : Context) : TacticM Built := do
  let source ← whnf c.program
  if source.isConstOf ``SysProg.skip then
    return ← finish (mkApp (mkConst ``List.nil [levelZero]) (mkConst ``Region))
      (mkAppN (mkConst ``Exposes.skip) c.args)
  if source.isAppOfArity ``SysProg.op 1 then
    let op := source.getAppArgs[0]!
    discard <| trueProof (mkApp2 (mkConst ``opClosed)
      (← mkAppM ``List.append #[c.locals, c.globals]) op)
    let region := mkAppN (mkConst ``primitive) #[c.timing, c.globals, c.locals, c.offset, op]
    let regions ← mkAppM ``List.singleton #[region]
    return ← finish regions (mkAppN (mkConst ``Exposes.op) (c.args ++ #[op]))
  if source.isAppOfArity ``SysProg.seq 2 then
    let a := source.getAppArgs[0]!
    let b := source.getAppArgs[1]!
    let left ← assemble {c with program := a}
    let right ← assemble {c with program := b}
    let regions ← mkAppM ``List.append #[left.regions, right.regions]
    return ← finish regions (mkAppN (mkConst ``Exposes.seq)
      (c.args ++ #[a, b, left.regions, right.regions, left.exposed, right.exposed]))
  unless source.isAppOfArity ``SysProg.call 3 do
    throwError "leaf ownership needs a finite sequence of primitive instructions and primitive-leaf calls"
  let callArgs := source.getAppArgs
  let selected := mkApp2 (mkConst ``CompletionAssembly.selectedGadget) c.gadgets callArgs[0]!
  let actual ← whnf selected
  unless actual.isAppOfArity ``Option.some 2 do throwError "leaf ownership: unknown gadget"
  let gadget := actual.getAppArgs[1]!
  let found ← prove (← mkEq selected actual)
  let body := mkApp (mkConst ``SysGadget.body) gadget
  let shape ← unsafe Meta.evalExpr SysProg (toTypeExpr SysProg) body
  unless primitiveSpine shape do
    throwError "primitive-leaf ownership must not expand loop or nested-call bodies; use their composition proofs"
  let plain ← trueProof (mkApp (mkConst ``PrimitiveSourceAssembly.noCalls) body)
  let expansion := mkAppN (mkConst ``expand)
    #[c.gadgets, c.globals, c.fuel, c.locals, c.active, c.offset, c.program]
  let type := toTypeExpr (Option (List SysOp))
  let some value ← unsafe Meta.evalExpr (Option (List SysOp)) type expansion
    | throwError "leaf ownership: source expansion failed"
  let ops ← saveOps value
  let accepted ← prove (← mkEq expansion (← mkAppM ``Option.some #[ops]))
  let expanded ← mkAppM ``expand_sound #[accepted]
  let exposed := mkAppN (mkConst ``PrimitiveSourceOwnership.call_exposed)
    (c.args ++ #[callArgs[0]!, callArgs[1]!, callArgs[2]!, gadget, ops, found, expanded, plain])
  let region := mkAppN (mkConst ``callRegion)
    #[c.globals, c.locals, c.offset, callArgs[2]!, gadget, callArgs[1]!, ops]
  finish (← mkAppM ``List.singleton #[region]) exposed

syntax "ownership_by_leaf_expansion" : tactic
elab_rules : tactic
  | `(tactic| ownership_by_leaf_expansion) => do
      let goal ← getMainGoal
      let pending := (← getGoals).drop 1
      goal.withContext do
        let target ← whnf (← goal.getType)
        unless target.isAppOfArity ``Block 7 do throwUnsupportedSyntax
        if target.hasFVar then throwUnsupportedSyntax
        let args := target.getAppArgs
        let program ← unsafe Meta.evalExpr SysProg (toTypeExpr SysProg) args[6]!
        let gadgets ← unsafe Meta.evalExpr (List SysGadget) (toTypeExpr (List SysGadget)) args[1]!
        let fuel := 1 + program.nodes + (gadgets.map (fun gadget ↦ gadget.body.nodes)).sum
        let context : Context :=
          ⟨args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, toExpr fuel⟩
        discard <| trueProof (mkApp2 (mkConst ``declarationsOK) context.globals context.gadgets)
        let built ← assemble context
        let result := mkAppN (mkConst ``Block.mk)
          (context.args ++ #[context.program, built.regions, built.exposed, built.safe])
        unless ← isDefEq (← inferType result) target do
          throwError "leaf ownership did not construct the requested source certificate"
        goal.assign result
      setGoals pending

end FormalRV.QParamSpecSys.LeafOwnershipAssembly
