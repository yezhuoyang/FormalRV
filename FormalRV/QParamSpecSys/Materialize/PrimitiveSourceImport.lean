import FormalRV.QParamSpecSys.Materialize.PrimitiveSourceList

/-! Read a canonical primitive file using an existing instruction-list constant. Every
instruction field is compared with the parsed text before constructing the exact parser
spine. Calls, guards, loops, extra skips and gadget declarations are refused, never dropped.
This only represents source data; resource proofs still use the canonical admission rules. -/
namespace FormalRV.QParamSpecSys.PrimitiveSourceImport
open Lean Elab Command Term FormalRV.System.SysProg FormalRV.QParamSys.Parser

private def primitiveOps? (program : SysProg) : Option (List SysOp) := Id.run do
  let mut body := program
  let mut ops : Array SysOp := #[]
  while true do
    match body with
    | .skip => return if ops.isEmpty then some [] else none
    | .op op => return some (ops.push op).toList
    | .seq (.op op) rest =>
      ops := ops.push op
      body := rest
    | _ => return none
  return none

syntax "sys_def_primitive " ident " from " str " using " term : command

elab_rules : command
  | `(sys_def_primitive $name:ident from $path:str using $input:term) => do
    let text ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString
    let .ok file := parseFile text | throwError "primitive source parse failed"
    unless file.gadgets.isEmpty do throwError "primitive source has gadget declarations"
    let some original := primitiveOps? file.body
      | throwError "source is not a canonical primitive sequence"
    liftTermElabM do
      let type := toTypeExpr (List SysOp)
      let expression ← Term.elabTermEnsuringType input type
      Term.synthesizeSyntheticMVarsNoPostponing
      let expression ← instantiateMVars expression
      let actual ← unsafe Meta.evalExpr (List SysOp) type expression
      let mut left := original
      let mut right := actual
      let mut index : Nat := 0
      while !left.isEmpty || !right.isEmpty do
        let op :: remaining := left | throwError "cached primitive list has extra instructions"
        let other :: tail := right | throwError "cached primitive list has missing instructions"
        unless decide (op = other) do
          throwError "cached primitive instruction {index} differs from the source"
        left := remaining
        right := tail
        index := index + 1
      let mapped := mkApp4 (mkConst ``List.map [levelZero, levelZero])
        (mkConst ``SysOp) (mkConst ``SysProg) (mkConst ``SysProg.op) expression
      let body := mkApp (mkConst ``spine) mapped
      let value := mkAppN (mkConst ``SysFile.mk)
        #[toExpr file.header, toExpr file.params, toExpr file.witness,
          toExpr file.gadgets, body, toExpr file.totals]
      withOptions (Lean.Elab.async.set · false) do
        Lean.addAndCompile (.defnDecl {
          name := (← getCurrNamespace) ++ name.getId, levelParams := []
          type := mkConst ``SysFile, value, hints := .regular 0, safety := .safe })
      logInfo m!"primitive source: every field of {index} instructions matched the parsed file"

end FormalRV.QParamSpecSys.PrimitiveSourceImport
