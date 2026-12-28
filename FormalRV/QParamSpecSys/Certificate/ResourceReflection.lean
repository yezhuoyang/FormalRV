import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

/-!
# Caching computed data for resource certificates

This module defines the commands `sys_trace`, `sys_ledger`, `sys_order` and `sys_nat`, which cache
computed data as ordinary Lean definitions so later proofs do not repeatedly expand the interpreter.
These commands prove nothing. A certificate must still prove the materialize and lifetime equations
against the cached values in the kernel, so inconsistent reflected data cannot produce a resource
certificate.
-/

namespace FormalRV.QParamSpecSys.ResourceReflection

open Lean Elab Command Term Meta FormalRV.System.SysProg

deriving instance Lean.ToExpr for Lifetimes.Lease
deriving instance Lean.ToExpr for Lifetimes.Ledger

/-- Preserve the exact list while bounding each compiled data declaration. These constants
contain candidate operations only; callers must still prove their original source equations. -/
private def quoteOperations (root : Name) (operations : List SysOp) : TermElabM Expr := do
  if operations.length ≤ 64 then return toExpr operations
  let type := toTypeExpr (List SysOp)
  let mut remaining := operations
  let mut chunks : Array Expr := #[]
  while !remaining.isEmpty do
    let name := root ++ Name.mkSimple s!"trace_chunk_{chunks.size}"
    withOptions (Lean.Elab.async.set · false) <| Meta.withFreshCache do
      Lean.addAndCompile (.defnDecl {
        name, levelParams := [], type, value := toExpr (remaining.take 64)
        hints := .regular 0, safety := .safe })
    chunks := chunks.push (mkConst name)
    remaining := remaining.drop 64
  let mut result := toExpr ([] : List SysOp)
  for chunk in chunks.reverse do
    result := mkApp3 (mkConst ``List.append [Level.zero]) (mkConst ``SysOp) chunk result
  return result

syntax "sys_trace " ident " := " term : command
syntax "sys_ledger " ident " := " term : command
syntax "sys_order " ident " := " term : command
syntax "sys_nat " ident " := " term : command

elab_rules : command
  | `(sys_nat $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr Nat
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let value ← unsafe Meta.evalExpr Nat type expression
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := []
      type := type, value := toExpr value
      hints := .regular 0, safety := .safe })
  | `(sys_order $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (List Nat)
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let value ← unsafe Meta.evalExpr (List Nat) type expression
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := []
      type := toTypeExpr (List Nat), value := toExpr value
      hints := .regular 0, safety := .safe })
  | `(sys_trace $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (Option (List SysOp))
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let some value ← unsafe Meta.evalExpr (Option (List SysOp)) type expression
      | throwError "system materialization failed"
    let fullName := (← getCurrNamespace) ++ name.getId
    let quoted ← quoteOperations fullName value
    withOptions (Lean.Elab.async.set · false) do
      Lean.addAndCompile (.defnDecl {
        name := fullName, levelParams := []
        type := toTypeExpr (List SysOp), value := quoted
        hints := .regular 0, safety := .safe })
  | `(sys_ledger $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (Option Lifetimes.Ledger)
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let some value ← unsafe Meta.evalExpr (Option Lifetimes.Ledger) type expression
      | throwError "system lifetime check failed"
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := []
      type := toTypeExpr Lifetimes.Ledger, value := toExpr value
      hints := .regular 0, safety := .safe })

end FormalRV.QParamSpecSys.ResourceReflection
