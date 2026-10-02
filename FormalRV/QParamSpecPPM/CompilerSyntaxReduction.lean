import FormalRV.QParam.GateLang
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Share reduction of repeated compiler syntax across generated proof obligations. Only
circuit and index-expression constructors are exposed; symbolic natural parameters stay
intact. Target replacement and every final theorem remain checked by Lean's kernel. -/

namespace FormalRV.QParamSpecPPM.CompilerSyntaxReduction

open Lean Meta Elab Tactic FormalRV.Shor.Program.GateLang

private partial def exposeData (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) :
    MetaM Expr := do
  if let some result := (← cache.get)[e]? then return result
  let ty ← whnf (← inferType e)
  if !(ty.isConstOf ``Circ || ty.isConstOf ``GExpr) then return e
  let .ok w := Kernel.whnf (← getEnv) (← getLCtx) e
    | throwError "kernel could not expose compiler syntax"
  unless w.getAppFn.isConst do return w
  unless (← getConstInfo w.getAppFn.constName!).isCtor do return w
  let result := mkAppN w.getAppFn (← w.getAppArgs.mapM (exposeData cache))
  cache.modify (·.insert e result)
  return result

private def exposeProjection (heads : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) :
    MetaM (Option Expr) := do
  let (major, index, rest) ← match e with
    | .proj name i major =>
      if isClass (← getEnv) name then return none
      else pure (major, i, #[])
    | _ => do
      unless e.getAppFn.isConst do return none
      let some info := (← getEnv).getProjectionFnInfo? e.getAppFn.constName!
        | return none
      if info.fromClass then return none
      let args := e.getAppArgs
      if args.size ≤ info.numParams then return none
      pure (args[info.numParams]!, info.i, args.extract (info.numParams+1) args.size)
  let value ← match (← heads.get)[major]? with
    | some value => pure value
    | none => do
      let .ok value := Kernel.whnf (← getEnv) (← getLCtx) major | return none
      heads.modify (·.insert major value)
      pure value
  let some field ← Meta.projectCore? value index | return none
  return some ((mkAppN field rest).headBeta)

/-- Normalize shared syntax once across the current goals. This proves no condition by
itself; it exposes the same condition for the existing syntax and arithmetic checkers. -/
elab "qppm_expose_compiler_syntax" : tactic => do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let heads ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let normalize := fun type => Meta.transform type (pre := fun e => do
    if let some result := (← cache.get)[e]? then return .done result
    if ← isProof e then return .done e
    if let some projected ← exposeProjection heads e then
      if projected != e then return .visit projected
    let ty ← whnf (← inferType e)
    if ty.isConstOf ``Circ || ty.isConstOf ``GExpr then
      return .done (← exposeData cache e)
    return .continue)
  let mut goals := []
  for g in ← getGoals do
    let mut current := g
    for decl in (← g.getDecl).lctx do
      unless decl.isImplementationDetail do
        current ← current.withContext do
          if ← isProp decl.type then
            current.replaceLocalDeclDefEq decl.fvarId (← normalize decl.type)
          else pure current
    let next ← current.withContext do
      current.replaceTargetDefEq (← normalize (← instantiateMVars (← current.getType)))
    goals := next :: goals
  setGoals goals.reverse

end FormalRV.QParamSpecPPM.CompilerSyntaxReduction
