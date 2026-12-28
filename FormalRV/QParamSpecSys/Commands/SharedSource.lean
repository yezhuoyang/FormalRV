import FormalRV.QParamSys.FromSys

/-!
# Reflecting a parsed system source into bounded definitions

This module defines the command `sys_def_shared`, which reflects a parsed source into bounded
definitions without changing its tree. Chunks are ordinary transparent constants, not assumed
contracts or proof axioms. Calls, guards, loop binders, instruction order and every operand stay
unchanged.
-/
namespace FormalRV.QParamSpecSys.SharedSource
open Lean Elab Command Term FormalRV.System.SysProg FormalRV.QParamSys.Parser

register_option sys.sharedSource.progressFile : String := {
  defValue := ""
  descr := "optional file reporting shared source import progress"
}

private def report (message : String) : TermElabM Unit := do
  let path := sys.sharedSource.progressFile.get (← getOptions)
  unless path.isEmpty do IO.FS.writeFile path (message ++ "\n")

private def chunkInputs (root : Name) (value : Expr) : Array Expr := Id.run do
  let mut work := [value]
  let mut inputs := #[]
  while !work.isEmpty do
    let expression :: rest := work | break
    work := rest
    if let .const name _ := expression.getAppFn then
      if root.isPrefixOf name then
        unless inputs.contains expression do inputs := inputs.push expression
        continue
    match expression with
    | .app fn arg => work := fn :: arg :: work
    | .lam _ type body _ | .forallE _ type body _ => work := type :: body :: work
    | .letE _ type val body _ => work := type :: val :: body :: work
    | .mdata _ body | .proj _ _ body => work := body :: work
    | _ => pure ()
  return inputs

private def storeChunk (chunkRoot : Name) (value : Expr) : StateRefT Nat TermElabM Expr := do
  let index ← get
  set (index + 1)
  let name := chunkRoot ++ Name.mkSimple s!"chunk_{index}"
  if index % 256 == 0 then report s!"checking source chunk {index}"
  -- Check each chunk before compiling or using it. Queuing thousands of asynchronous
  -- declarations retains their environments and delays a failed prerequisite until later.
  withOptions (Lean.Elab.async.set · false) <| Meta.withFreshCache do
    -- Pass previously shared subtrees as real arguments. Closed constructor thunks can
    -- otherwise form one native initialization chain as deep as the original source.
    -- Beta reduction restores the exact original tree; no sequence is reassociated.
    let inputs := chunkInputs chunkRoot value
    let declarations := inputs.mapIdx fun i _ ↦
      (Name.mkSimple s!"part_{i}", Lean.mkConst ``SysProg)
    Meta.withLocalDeclsDND declarations fun parameters => do
      let body := value.replace fun expression ↦
        (inputs.findIdx? (· == expression)).map (parameters[·]!)
      let declaration := Declaration.defnDecl {
        name, levelParams := []
        type := ← Meta.mkForallFVars parameters (mkConst ``SysProg)
        value := ← Meta.mkLambdaFVars parameters body
        hints := .regular 0, safety := .safe }
      Lean.addDecl declaration
      setEnv (← ofExcept (Lean.Compiler.setInlineAttribute (← getEnv) name .noinline))
      Lean.compileDecl declaration
      return mkAppN (mkConst name) inputs

private inductive QuoteWork where
  | visit (program : SysProg)
  | sequence
  | loop (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr) (period : Time)
  | guard (records : List RecordBand)

private def quoteProgram (chunkRoot : Name) (program : SysProg) :
    StateRefT Nat TermElabM (Expr × Nat) := do
  -- A source may contain hundreds of thousands of sequential nodes. An explicit
  -- postorder stack preserves the exact tree while bounding the interpreter stack.
  let mut work := [QuoteWork.visit program]
  let mut values : List (Expr × Nat) := []
  while !work.isEmpty do
    let task :: rest := work | throwError "source quotation lost its next task"
    work := rest
    let result ← match task with
      | .visit (.seq a b) =>
          work := .visit a :: .visit b :: .sequence :: work
          pure none
      | .visit (.forRange binder lo hi period body) =>
          work := .visit body :: .loop binder lo hi period :: work
          pure none
      | .visit (.guard records body) =>
          work := .visit body :: .guard records :: work
          pure none
      | .visit other => pure (some (toExpr other, 1))
      | .sequence => do
          let (b, bn) :: (a, an) :: tail := values
            | throwError "source quotation lost a sequence operand"
          values := tail
          pure (some (mkApp2 (mkConst ``SysProg.seq) a b, an + bn + 1))
      | .loop binder lo hi period => do
          let (body, size) :: tail := values
            | throwError "source quotation lost a loop body"
          values := tail
          pure (some (mkAppN (mkConst ``SysProg.forRange)
            #[toExpr binder, toExpr lo, toExpr hi, toExpr period, body], size + 1))
      | .guard records => do
          let (body, size) :: tail := values
            | throwError "source quotation lost a guard body"
          values := tail
          pure (some (mkApp2 (mkConst ``SysProg.guard) (toExpr records) body, size + 1))
    if let some (value, size) := result then
      let shared ← if size ≥ 128 then pure (← storeChunk chunkRoot value, 1)
        else pure (value, size)
      values := shared :: values
  let [result] := values | throwError "source quotation has an incomplete result"
  return result

syntax "sys_def_shared " ident " from " str : command

elab_rules : command
  | `(sys_def_shared $name:ident from $path:str) => do
    let text ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString
    let .ok file := parseFile text | throwError "sys_def_shared: source parse failed"
    liftTermElabM do
      report "source parsed; quoting complete tree"
      let fullName := (← getCurrNamespace) ++ name.getId
      let value ← (do
        let body ← quoteProgram fullName file.body
        let gadgets ← file.gadgets.mapM fun (gadget : SysGadget) => do
          let part ← quoteProgram fullName gadget.body
          pure (mkAppN (mkConst ``SysGadget.mk)
            #[toExpr gadget.name, toExpr gadget.formals, toExpr gadget.span,
              part.1, toExpr gadget.totals])
        let gadgets := gadgets.foldr (fun gadget tail ↦
          mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``SysGadget) gadget tail)
          (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``SysGadget))
        pure (mkAppN (mkConst ``SysFile.mk)
          #[toExpr file.header, toExpr file.params, toExpr file.witness,
            gadgets, body.1, toExpr file.totals])).run' 0
      report "checking complete source definition"
      withOptions (Lean.Elab.async.set · false) do
        Lean.addAndCompile (.defnDecl {
          name := fullName, levelParams := [], type := mkConst ``SysFile, value
          hints := .regular 0, safety := .safe })
      report "complete source definition checked"

end FormalRV.QParamSpecSys.SharedSource
