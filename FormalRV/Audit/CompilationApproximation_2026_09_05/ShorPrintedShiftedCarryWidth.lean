import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardConditions
import FormalRV.QParamSpecPPM.CertifiedRightLoopWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryLoopConditions
import FormalRV.QParamSpecPPM.CertifiedBackwardWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
open ShorPrintedShiftedCarry (certificate)
attribute [local irreducible] certificate loopCertificate

theorem loop_width (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (loopCertificate kind dim D R M cmap off site record hs).width =
      .mul (.sub (.var "bits") (.lit 0)) (recordStep kind dim D R M [] (.lit 0) (.lit 0)) := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)))
    (.add record (.mul (.sub (.var "k") (.lit 0))
      (recordStep kind dim D R M cmap off record)))
  trans GExpr.mul (.sub (.var "bits") (.lit 0))
    (recordPitch "k" (.var "bits") (count kind dim D R M cmap off record).records)
  · refine CertifiedPacket.deriveLoopH_width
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

#verify_clean loop_width
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry


set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
attribute [local irreducible] certificate loopCertificate

theorem loop_width (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (loopCertificate kind dim D R M cmap off site record hs).width =
      .mul (.var "bits") (recordStep kind dim D R M [] (.lit 0) (.lit 0)) := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (.var "k") (.lit 103)))
    (.add record (.mul (.var "k") (recordStep kind dim D R M cmap off record)))
  trans GExpr.mul (.var "bits")
    (recordPitch "k" (.var "bits") (count kind dim D R M cmap off record).records)
  · refine CertifiedBackwardLocal.deriveLoop_width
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

#verify_clean loop_width
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
