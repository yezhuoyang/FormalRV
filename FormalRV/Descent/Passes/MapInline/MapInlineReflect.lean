import FormalRV.Descent.Passes.MapInline.MapInline
import FormalRV.QParamSpec.FromProg

/-!
# The inlined source, as a literal

`gadgets_eval_def name := e` evaluates `e : Option GadgetEnv` when the file is elaborated and
defines `name` as the reflected literal list of gadgets, so that proofs about the inlined source
(admission, row contracts) read its bodies the way they read a parsed source (`prog_env`).  This
proves nothing: each use proves `e = some name` separately, in the kernel.
-/

namespace FormalRV.Descent.Passes.MapInline

open Lean Elab Command Term Meta
open FormalRV.Shor.Program.GateLang

private def gadgetDefToExpr (d : GadgetDef) : Expr :=
  mkApp4 (mkConst ``GadgetDef.mk) (toExpr d.name) (toExpr d.params) (toExpr d.body) (toExpr d.doc)

instance : ToExpr GadgetDef where
  toExpr := gadgetDefToExpr
  toTypeExpr := mkConst ``GadgetDef

/-- Cache an evaluated gadget list as a literal definition. -/
syntax "gadgets_eval_def " ident " := " term : command
elab_rules : command
  | `(gadgets_eval_def $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (Option (List GadgetDef))
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let some value ← unsafe Meta.evalExpr (Option (List GadgetDef)) type expression
      | throwError "gadgets_eval_def: the expression evaluates to none"
    let full := (← getCurrNamespace) ++ name.getId
    Lean.addAndCompile (.defnDecl {
      name := full, levelParams := []
      type := toTypeExpr (List GadgetDef), value := toExpr value
      hints := .abbrev, safety := .safe })
    Lean.enableRealizationsForConst full

end FormalRV.Descent.Passes.MapInline
