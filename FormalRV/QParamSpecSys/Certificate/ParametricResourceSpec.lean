import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec
import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-!
# Symbolic resource quantities

This module reads symbolic resource quantities with the index reader, the lexical scope checker and
the natural evaluator: `quantity`, `clause`, `readParsed`, `read` (`read_of_parsed`) and `evaluate`
(`evaluate_append`, `literal_compatibility`). Named-field, unit, duplicate and gadget-name
validation is delegated to the canonical resource reader after replacing only quantities with typed
zero placeholders. Evaluation feeds the upper and lower budget readers; this adds no resource
semantics.
-/
namespace FormalRV.QParamSpecSys.ParametricResourceSpec
open FormalRV.QEC.Parametric FormalRV.QParamSys.Parser

def quantity (dimension text : String) : Except String IdxExpr := do
  let words := ((text.replace "\t" " ").splitOn " ").filter (· != "")
  let unit :: reversed := words.reverse | throw "resource: missing explicit unit"
  if reversed.isEmpty then throw "resource: missing expression"
  let scale ← parseMachineQuantity dimension ("1 " ++ unit)
  let some expression := FormalRV.QParamQEC.parseIdx (String.intercalate " " reversed.reverse)
    | throw "resource: invalid index expression"
  return if scale == 1 then expression else .mul (.lit scale) expression

def clause (scope : String) (names : List String) (text : String) :
    Except String (String × List (String × IdxExpr)) := do
  let text := text.trimAscii.toString
  unless text.startsWith "resource {" && text.endsWith "}" do
    throw "resource: expected closed resource clause"
  let body := ((text.drop 10).toString.dropEnd 1).toString
  let mut fields := []
  let mut masked := []
  for entry in body.splitOn "," do
    let [key, value] := entry.splitOn ":" | throw "resource: malformed field"
    let key := key.trimAscii.toString
    let (field, dimension) ← resourceField scope key
    let expression : IdxExpr ← if scope == "factory" then
        (parseMachineQuantity dimension value).map IdxExpr.lit
      else quantity dimension value
    unless ParameterScope.expressions names [expression] do
      throw s!"spec {scope}: undeclared parameter or non-scalar resource quantity"
    let some unit := machineUnit dimension | throw "resource: unknown dimension"
    fields := fields ++ [(field, expression)]
    masked := masked ++ [key ++ ": 0 " ++ unit]
  return ("  resource { " ++ String.intercalate ", " masked ++ " }", fields)

def readParsed (file : SysFile) (source : String) : Except String (List (String × IdxExpr)) := do
  let mut lines := []
  let mut fields := []
  let mut pending : Option (String × String) := none
  for raw in source.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    match pending with
    | some (scope, before) =>
        unless raw.startsWith " " || raw.startsWith "\t" do
          throw s!"spec {scope}: resource clause must be indented"
        let accumulated := (before ++ " " ++ line).trimAscii.toString
        if accumulated.endsWith "}" then
          let names := file.params ++ ((file.gadgets.find? (·.name == scope)).map
            (·.formals)).getD []
          let (masked, expressions) ← clause scope names accumulated
          lines := masked :: lines
          fields := fields ++ expressions
          pending := none
        else pending := some (scope, accumulated)
    | none =>
        lines := raw :: lines
        if line.startsWith "spec " then
          unless line.endsWith ":" do throw "expected spec name:"
          pending := some (((line.drop 5).toString.dropEnd 1).toString.trimAscii.toString, "")
  if pending.isSome then throw "resource: unclosed specification"
  let validated ← parseNamedResourceSpecs (String.intercalate "\n" lines.reverse)
  unless validated.map Prod.fst == fields.map Prod.fst do
    throw "resource: quantity association disagrees with named field validation"
  return fields

def read (source : String) : Except String (List (String × IdxExpr)) := do
  let file ← parseFile source
  readParsed file source

theorem read_of_parsed (source : String) (file : SysFile)
    (parsed : parseFile source = .ok file) : read source = readParsed file source := by
  unfold read
  rw [parsed]
  rfl

def evaluate (env : String → Nat) (fields : List (String × IdxExpr)) : List (String × Nat) :=
  fields.map (fun (name, expression) ↦ (name, expression.eval env))

theorem evaluate_append (env : String → Nat) (a b : List (String × IdxExpr)) :
    evaluate env (a ++ b) = evaluate env a ++ evaluate env b := List.map_append

theorem literal_compatibility (env : String → Nat) (fields : List (String × Nat)) :
    evaluate env (fields.map (fun (name, value) ↦ (name, IdxExpr.lit value))) = fields := by
  simp [evaluate, List.map_map, Function.comp_def, nexpr_eval]

open Lean Elab Command in
syntax "sys_resource_expressions " ident " from " str : command

open Lean Elab Command in
elab_rules : command
  | `(sys_resource_expressions $name:ident from $path:str) => do
    let source ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
    let fields ← match read source with
      | .ok fields => pure fields
      | .error message => throwError "{message}"
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ name.getId
        levelParams := []
        type := toTypeExpr (List (String × IdxExpr))
        value := toExpr fields
        hints := .regular 0
        safety := .safe })

#verify_clean evaluate_append
#verify_clean literal_compatibility
#verify_clean read_of_parsed
end FormalRV.QParamSpecSys.ParametricResourceSpec
