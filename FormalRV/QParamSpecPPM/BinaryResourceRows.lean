import FormalRV.QParamSpecPPM.BinaryRetainedResources
import FormalRV.QParamSpecPPM.LegacyOperationResources
import FormalRV.QParamSpecPPM.ResourceInputScope

/-! Saved operation rows for retained recursion. The certificate checks the written bound
mode, exact natural count values, all resource executions, and finite execution existence.
It makes no quantum assertion or layout/admission claim. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM

open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open ResourceExpressions ResourceUsage RetainedResourceExecution

structure RetainedOperationCertificate (row : LegacyOperationResources.Row)
    (gs : List PPMGadget) (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv)
    (context : Ctx) (body : QParamPPMAST) (cost : Cost) : Prop where
  upper : row.bound = some .upper
  values : row.counts.Value de fuel context cost
  bounded : Budget gs ae env body cost
  exists_run : ∃ n, Run gs ae env body n

theorem RetainedOperationCertificate.error_at {row : LegacyOperationResources.Row}
    {gs : List PPMGadget} {de : DefEnv} {fuel : Nat} {env : VarEnv} {ae : ArrEnv}
    {context : Ctx} {body : QParamPPMAST} {cost : Cost}
    (h : RetainedOperationCertificate row gs de fuel env ae context body cost) :
    LegacyOperationResources.ErrorAt row de fuel context 0 := by
  simp only [LegacyOperationResources.ErrorAt, h.values.2.2.2, Complex.zero_im, Complex.zero_re]
  exact ⟨trivial, le_rfl, le_rfl⟩

namespace BinaryRetainedResources

/-- The shared summary already has proved zero synthesis error. Use the literal zero in
the printed row; this operation is specific to the supported exact resource capsule. -/
def Capsule.operationSummary {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) : Counts :=
  { certificate.summary with synthEps := .lit 0 }

theorem Capsule.operationSummary_value {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) (de : DefEnv) (fuel d W : Nat) (c : Ctx)
    (hd : c.lookupVar depth = (d : ℂ)) (hw : c.lookupVar width = (W : ℂ)) :
    certificate.operationSummary.Value de fuel c (certificate.bound d W) := by
  have h := certificate.summary_value de fuel d W c hd hw
  exact ⟨h.1, h.2.1, h.2.2.1, by simp [operationSummary, evalF_lit_any]⟩

/-- The actual saved row is discharged by the capsule, the actual first-match lookup,
and bindings for just the two natural parameters read by the resource expression. -/
theorem Capsule.saved_row {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) (row : LegacyOperationResources.Row)
    (written : row.counts = certificate.operationSummary) (mode : row.bound = some .upper)
    (gs : List PPMGadget) (found : gs.find? (fun h ↦ h.name == g.name) = some g)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings [depth, width] [] env ae c) :
    RetainedOperationCertificate row gs de fuel env ae c g.body
      (certificate.bound ((.var depth : GExpr).eval env ae) ((.var width : GExpr).eval env ae)) := by
  refine ⟨mode, ?_, certificate.budget gs found _ _ env ae rfl rfl,
    certificate.exists_run gs found _ env ae rfl⟩
  rw [written]
  exact certificate.operationSummary_value de fuel _ _ c
    (bindings.scalars depth (by simp)) (bindings.scalars width (by simp))

#verify_clean Capsule.operationSummary_value
#verify_clean Capsule.saved_row

end BinaryRetainedResources

#verify_clean RetainedOperationCertificate.error_at

end FormalRV.QParamSpecPPM
