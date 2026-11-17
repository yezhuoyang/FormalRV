import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
# Binding a large `.qppm` file for the kernel only

`qppm_file_def` (`FromQppm`) declares the parse of a whole `.qppm` file and compiles the
declaration.  The declaration is one literal, and the code generator walks it as one chain of
bindings: on a stage of about two megabytes (IonQ 2026, 80 gadgets) it exhausts the thread stack,
while the same file is read, declared and checked by the kernel in seconds.

`qppm_file_def_kernel name from "…/f.qppm"` declares the same constant, the same parse of the same
file through the same reader, and does not compile it.  It is for the statements that the kernel
decides (`qppm_kernel_rfl`, `decide`): the pins of an artifact to the pass chain's output need
nothing else.  The constant cannot be evaluated by `#eval` or by `native_decide`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM

open Lean Lean.Elab FormalRV.QParamPPM

syntax (name := qppmFileDefKernel) "qppm_file_def_kernel " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qppmFileDefKernel]
def elabQppmFileDefKernel : CommandElab := fun stx => do
  match stx with
  | `(qppm_file_def_kernel $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseFile src with
      | .error e => throwError s!"qppm_file_def_kernel: {p} REFUSED — {e}"
      | .ok f =>
          let val := toExpr f
          liftTermElabM do
            Lean.addDecl (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``QppmFile
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecPPM
