import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardConditions
import FormalRV.QParamSpecPPM.CertifiedRightLoopExact
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryLoopConditions
import FormalRV.QParamSpecPPM.CertifiedBackwardExact

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
open ShorPrintedShiftedCarry (certificate)
attribute [local irreducible] certificate loopCertificate

theorem loop_isExact (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.isExact = true := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)))
    (.add record (.mul (.sub (.var "k") (.lit 0))
      (recordStep kind dim D R M cmap off record)))
  trans c.forget.packet.isExact
  · refine CertifiedPacket.deriveLoopH_isExact
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      "k" (.lit 0) (.var "bits") (count kind dim D R M cmap off record)
      (child kind dim D R M off) (.lit 103) ?_ hy c.forget ?_ ?_ ?_
      (loopCertificate kind dim D R M cmap off site record hs) ?_
    · cases kind <;> qppm_kernel_rfl
    · simp only [child]
      rfl
    · cases kind <;> qppm_kernel_rfl
    · cases kind <;> qppm_kernel_rfl
    · unfold loopCertificate
      exact (Option.some_get _).symm
  · cases kind <;> qppm_kernel_rfl

#verify_clean loop_isExact
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry


set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
attribute [local irreducible] certificate loopCertificate

theorem loop_isExact (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.isExact = true := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (.var "k") (.lit 103)))
    (.add record (.mul (.var "k") (recordStep kind dim D R M cmap off record)))
  trans c.packet.isExact
  · refine CertifiedBackwardLocal.deriveLoop_isExact
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      "k" (.var "bits") (count kind dim D R M cmap off record)
      (child kind dim D R M off) (.lit 103) ?_ hy c ?_ ?_ ?_
      (loopCertificate kind dim D R M cmap off site record hs) ?_
    · cases kind <;> qppm_kernel_rfl
    · simp only [child]
      rfl
    · cases kind <;> qppm_kernel_rfl
    · cases kind <;> qppm_kernel_rfl
    · unfold loopCertificate
      exact (Option.some_get _).symm
  · cases kind <;> qppm_kernel_rfl

#verify_clean loop_isExact
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
