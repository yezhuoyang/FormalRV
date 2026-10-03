import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorRecordWidthScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorCellControlCopyAt.certificate ShorMCP.called
attribute [local irreducible] records1 records2

noncomputable def recordWidth (dim D R M : Nat) : GExpr :=
  let copy := (ShorCellControlCopy.scope (.lit 0)).records
  .add (.add copy (ShorMCP.recordWidth dim D R M)) copy

theorem width_formula (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (hr : "r" ∉ site.freeVars []) :
    (certificate dim D R M cmap off site record hb hk hw hs hr).width =
      recordWidth dim D R M := by
  change GExpr.add (.add (first dim D R M cmap off site record).width
    (middle dim D R M cmap off site record hb hk hw hs hr).width)
    (last dim D R M cmap off site record).width = _
  simp only [first, middle, last, CertifiedPacket.withExits, CertifiedFuel.increase,
    CertifiedPacket.embedCall, CertifiedPacket.embed, CertifiedPacket.retarget]
  rw [ShorCellControlCopyAt.width_formula, ShorMCP.width_formula,
    ShorCellControlCopyAt.width_formula]
  rfl

theorem width_fresh (v : String) (dim D R M : Nat) (hv : v ≠ "bits") :
    v ∉ (recordWidth dim D R M).freeVars [] := by
  have hm := ShorMCP.width_fresh v dim D R M hv
  simp [recordWidth, FormalRV.Symbolic.NExpr.freeVars, hm, ShorCellControlCopyAt.width_fresh]

theorem bounded_width (v : String) (bound : GExpr) (dim D R M : Nat) (hv : v ≠ "bits") :
    (FormalRV.QParam.ExprBounds.upperBound v bound (recordWidth dim D R M)).isSome = true := by
  rw [FormalRV.QParam.ExprBounds.upperBound_of_not_free v bound
    (recordWidth dim D R M) (width_fresh v dim D R M hv)]
  rfl


theorem width_eval (dim D R M : Nat) (env : VarEnv) :
    (recordWidth dim D R M).eval env [] =
      (5736 * (GExpr.var "bits").eval env [] + 927) * (GExpr.var "bits").eval env [] + 36 := by
  simp only [recordWidth, ShorMCP.recordWidth, nexpr_eval, Nat.sub_zero,
    ShorRecordWidthScalars.inPlace, ShorMCPEncodeLoop.record_scalar,
    ShorRecordWidthScalars.mcpCopy, ShorRecordWidthScalars.cellCopy]
  ring

#verify_clean width_eval

#verify_clean width_formula
#verify_clean width_fresh
#verify_clean bounded_width
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
