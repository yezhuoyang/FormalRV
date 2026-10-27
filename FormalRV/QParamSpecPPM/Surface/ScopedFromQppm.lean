import FormalRV.QParamPPM.ScopedCalls
import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
# Reading a `.qppm` artifact with its resource-scope expansion

This module defines the command `qppm_scoped_def` (elaborated by `elabQppmScopedDef`), which reads the
actual artifact and materializes its checked resource-scope expansion. The command supplies syntax only;
clients prove the exact `inlineCallsScoped` equation in the kernel. It never installs a proof of its own
successful execution.
-/

namespace FormalRV.QParamSpecPPM

open Lean Lean.Elab Lean.Elab.Command
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.Shor.Program.GateLang

syntax (name := qppmScopedDef) "qppm_scoped_def " ident " from " str " at_depth " num : command

@[command_elab qppmScopedDef]
def elabQppmScopedDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_scoped_def $nm:ident from $path:str at_depth $depthStx:num) =>
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
      let f ← match Parser.parseFile src with
        | .error e => throwError "qppm_scoped_def: {path.getString}: {e}"
        | .ok f => pure f
      let (p, width) ← match inlineCallsScoped f.gadgets depthStx.getNat f.prog with
        | none => throwError "qppm_scoped_def: resource scope refused; check call arity, private ancilla preparation/escape, loop pitch, and fuel"
        | some r => pure r
      let base := (← getCurrNamespace) ++ nm.getId
      for (name, ty, value) in
          [(base ++ `file, mkConst ``QppmFile, toExpr f),
           (base, mkConst ``QParamPPMAST, toExpr p),
           (base ++ `ancWidth, mkConst ``GExpr, toExpr width)] do
        liftTermElabM do
          Lean.addAndCompile (.defnDecl {
            name := name
            levelParams := []
            type := ty
            value := value
            hints := .abbrev
            safety := .safe })
          Lean.enableRealizationsForConst name
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecPPM
