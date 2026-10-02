import FormalRV.QParamSpecPPM.CertifiedAssociation
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPSyntax
import FormalRV.QParamSpecPPM.CertifiedCallEmbed
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellUnit

/-! Assemble already certified printed blocks into the exact retained MCP body. This is a
composition rule; the in-place multiplication child remains a separate proof obligation. -/
set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPTarget
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

noncomputable def assemble {dim D R M sf tf s0 r0 off src}
    (a : ShorActualInPlace.Actuals) (site : GExpr)
    (c : CertifiedPacket.Certificate (ShorPrintedReadout.printedContext dim D R M)
      sf tf s0 r0 off src (body a)) :
    CertifiedPacket.Certificate (ShorPrintedReadout.printedContext dim D R M)
      sf (tf + (AllocatedAssociation.normalize (body a)).shape.cost) s0 r0 off src
      (ScopedCallBoundary.targetBody targetGadget (ShorMCPTarget.callArgs a) site) :=
  CertifiedPacket.retarget
    (CertifiedPacket.associate c (AllocatedAssociation.normalize (body a)).shape) (pin a site).symm

theorem assemble_bounds {dim D R M sf tf s0 r0 off src}
    (a : ShorActualInPlace.Actuals) (site : GExpr)
    (c : CertifiedPacket.Certificate (ShorPrintedReadout.printedContext dim D R M)
      sf tf s0 r0 off src (body a)) (env : VarEnv) :
    (assemble a site c).packet.bounds env = c.packet.bounds env := by
  unfold assemble
  rw [CertifiedPacket.retarget_bounds]
  rfl

#verify_clean assemble
#verify_clean assemble_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPTarget
