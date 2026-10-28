import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.QParamQEC.FromQec

/-!
# Caching parsed QEC data as definitions

This module defines the command `artifact_qec_def`, which caches parsed QEC data as ordinary definitions.
The command proves nothing: every use must separately prove the source-text association in the kernel.
The pattern is shared with system trace reflection and the readout semantic boundary.
-/

namespace FormalRV.Compile.ArtifactReflection
open Lean Elab Command Term Meta

deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Band
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.LFactor
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.CReg
deriving instance Lean.ToExpr for FormalRV.QParamPPM.CReg
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.CSel
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.SAddr
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.AllocReg
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Fan
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.MergedBlock
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.SplitSite
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.ExtractSite
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Region
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.MagicKind
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.PrepState
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.PpmRotSpec
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Stmt
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Prog
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Formal
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Totals
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.Gadget
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.CodeOper
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.CodePhase
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.CodeGate
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.CodeBlock
deriving instance Lean.ToExpr for FormalRV.QParamQEC.Syntax.File

syntax "artifact_qec_def " ident " := " term : command
elab_rules : command
  | `(artifact_qec_def $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (Option FormalRV.QParamQEC.Syntax.File)
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let some value ← unsafe Meta.evalExpr (Option FormalRV.QParamQEC.Syntax.File) type expression
      | throwError "QEC artifact parser refused the input"
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := []
      type := toTypeExpr FormalRV.QParamQEC.Syntax.File, value := toExpr value
      hints := .regular 0, safety := .safe })

end FormalRV.Compile.ArtifactReflection
