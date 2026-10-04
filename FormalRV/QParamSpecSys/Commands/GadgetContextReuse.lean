import FormalRV.QParamSpecSys.Commands.GadgetSourceReuse
import FormalRV.QParamSpecSys.Commands.GadgetInterfaceSpec

/-! Import selected named library definitions and their public context from a caller file.
This is a scoped source reader, not validation of the excluded caller program. Every selected
gadget field is compared; the canonical readers validate its syntax, interfaces, parameter
scopes, quantities and machine units. Whole-program admission remains a separate obligation.
-/
namespace FormalRV.QParamSpecSys.GadgetContextReuse
open Lean Elab Command Term FormalRV.System.SysProg FormalRV.QParamSys.Parser

/-- Keep selected top-level definitions verbatim. Only the synthetic entry point is new;
it asserts nothing about the caller. Missing or repeated selected names are refused.
Large unselected bodies and spans are never parsed as part of a leaf proof. -/
def selectedSource (source : String) (names : List String) : Except String String := do
  unless !names.isEmpty && names.eraseDups.length == names.length do
    throw "gadget context: expected distinct, nonempty selected names"
  let mut selected := false
  let mut seen : List String := []
  let mut lines : List String := []
  for raw in source.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    let indented := raw.startsWith " " || raw.startsWith "\t"
    if !indented && !line.isEmpty then
      selected := false
      if line.startsWith "gadget " then
        let name := (((line.drop 7).toString.splitOn "[").headD "").splitOn "(" |>.headD ""
        let name := name.trimAscii.toString
        if names.contains name then
          if seen.contains name then throw "gadget context: duplicate selected definition"
          seen := name :: seen
          selected := true
      else if line.startsWith "spec " then
        let name := ((line.drop 5).toString.dropEnd 1).toString.trimAscii.toString
        selected := names.contains name || name == "program"
      else if line.startsWith "machine {" then
        selected := true
      else if line.startsWith "params " || line.startsWith "witness " then
        lines := raw :: lines
    if selected || (!indented && raw.startsWith "#") then lines := raw :: lines
  unless names.all seen.contains do throw "gadget context: missing selected definition"
  return String.intercalate "\n" lines.reverse ++
    "\nprogram[data: 0, ancilla: 0, c: 0, syndrome: 0]:\n  skip\n"

syntax "sys_reuse_gadget_context " ident ident ident ident " from " str " using " term : command

elab_rules : command
  | `(sys_reuse_gadget_context $gadgets:ident $interfaces:ident $fields:ident $machine:ident
        from $path:str using $input:term) => do
    let text ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString
    let (expression, library) ← liftTermElabM do
      let type := toTypeExpr (List SysGadget)
      let expression ← Term.elabTermEnsuringType input type
      Term.synthesizeSyntheticMVarsNoPostponing
      let expression ← instantiateMVars expression
      let library ← unsafe Meta.evalExpr (List SysGadget) type expression
      pure (expression, library)
    let selected ← match selectedSource text (library.map (·.name)) with
      | .ok selected => pure selected
      | .error message => throwError "{message}"
    let file ← match parseFile selected with
      | .ok file => pure file
      | .error message => throwError "{message}"
    let declarations ← match GadgetInterfaceSpec.readParsed file selected with
      | .ok declarations => pure declarations
      | .error message => throwError "{message}"
    let stripped := String.intercalate "\n" ((selected.splitOn "\n").filter fun raw ↦
      !raw.trimAscii.toString.startsWith "resource_interface")
    let quantities ← match ParametricResourceSpec.readParsed file stripped with
      | .ok quantities => pure quantities
      | .error message => throwError "{message}"
    match parseMachineUnits text with
    | .ok _ => pure ()
    | .error message => throwError "{message}"
    let supply := parseBlockKV "machine" text
    liftTermElabM do
      let type := toTypeExpr (List SysGadget)
      unless GadgetSourceReuse.agrees file library do
        throwError "gadget reuse: empty library, missing name, or changed gadget definition"
      withOptions (Lean.Elab.async.set · false) do
        for (name, type, value) in
            [(gadgets.getId, type, expression),
             (interfaces.getId, toTypeExpr (List (String × GadgetInterfaceSpec.Declaration)),
               toExpr declarations),
             (fields.getId, toTypeExpr (List (String × FormalRV.QEC.Parametric.IdxExpr)),
               toExpr quantities),
             (machine.getId, toTypeExpr (List (String × Nat)), toExpr supply)] do
          Lean.addAndCompile (.defnDecl {
            name := (← getCurrNamespace) ++ name, levelParams := [], type,
            value, hints := .regular 0, safety := .safe })
      logInfo m!"gadget context reuse: scoped parse; checked {library.map (·.name)} and public context"

#verify_clean selectedSource
end FormalRV.QParamSpecSys.GadgetContextReuse
