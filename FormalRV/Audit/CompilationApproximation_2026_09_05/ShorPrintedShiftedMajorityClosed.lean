import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedDescendingClosed

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedMajorityClosed
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedReadout (printedContext)
open ShorPrintedShiftedDescendingClosed (args bindings binder_pin)

theorem source_pin :
    Circ.forRangeH "k" (.lit 0) (.var "bits") (ShorPrintedShiftedCarry.source .maj) =
      ScopedCallBoundary.sourceBody ShorMajorityChain.gadget args := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    QParamPPMAST.forRangeH "k" (.lit 0) (.var "bits") (ShorPrintedShiftedCarry.target .maj) =
      ScopedCallBoundary.targetBody ShorMajorityChain.parentGadget args site := by
  have shape : ShorMajorityChain.parentGadget.body = ShorMajorityChain.target := by
    qppm_kernel_rfl
  have params : ShorMajorityChain.parentGadget.params.zip args = bindings := by
    qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [shape, params]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  rw [hm, List.append_nil]
  change _ = ShorMajorityChain.target.substEWithAvoid (site.freeVars []) bindings
  unfold ShorMajorityChain.target
  rw [QParamPPMAST.substEWithAvoid, binder_pin _ site hs]
  qppm_kernel_rfl

attribute [local irreducible] ShorPrintedShiftedForwardCarry.loopCertificate
noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 18 2051
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!majChain" args MapExpr.idM) (.call "!ctl!majChain" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := ShorMajorityChain.gadget)
    (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorPrintedShiftedForwardCarry.loopCertificate .maj dim D R M cmap off site record hs)
    rfl rfl source_pin (target_pin site hs)

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (ho : "k" ∉ off.freeVars []) (hs : "k" ∉ site.freeVars [])
    (hr : "k" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 103 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 309 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (called dim D R M cmap off site record hs).packet.conditions env := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ShorPrintedShiftedForwardCarry.loop_physical_admission .maj dim D R M cmap
      off site record env ho hs hr hdata hanc hrec hfit⟩
  all_goals first | qppm_kernel_rfl | decide

#verify_clean source_pin
#verify_clean target_pin
#verify_clean called
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedMajorityClosed
