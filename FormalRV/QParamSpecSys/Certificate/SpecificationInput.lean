import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec

/-! Validate a separate compiler specification input against the actual target declarations.
Reuse the canonical named-clause reader, supplying only declaration headers from the real
target. No gadget body or resource envelope is invented. Like sys_contract_fields, importing
parsed fields is an elaboration boundary; subsequent field agreement is kernel checked.
-/
namespace FormalRV.QParamSpecSys.SpecificationInput

def read (input target : String) : Except String (List (String × Nat)) := do
  for raw in input.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    unless line.startsWith "spec " || line.startsWith "resource " do
      throw "specification input may contain only named resource contracts"
    if line.startsWith "resource " && !(raw.startsWith " " || raw.startsWith "\t") then
      throw "specification input resource clause must be indented"
  let declarations := (target.splitOn "\n").filter (fun line ↦ line.startsWith "gadget ")
  parseNamedResourceSpecs (input ++ "\n" ++ String.intercalate "\n" declarations)

open Lean Elab Command in
syntax "sys_specification_input " ident " from " str " against " str : command

open Lean Elab Command in
elab_rules : command
  | `(sys_specification_input $name:ident from $input:str against $target:str) => do
    let inputText ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg input.getString)
    let targetText ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg target.getString)
    let fields ← match read inputText targetText with
      | .ok fields => pure fields
      | .error message => throwError "{message}"
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ name.getId
        levelParams := []
        type := toTypeExpr (List (String × Nat))
        value := toExpr fields
        hints := .regular 0
        safety := .safe })

end FormalRV.QParamSpecSys.SpecificationInput
