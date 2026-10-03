import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedMajorityClosed
import FormalRV.QParamSpecPPM.CertifiedRightLoopMetadata
import FormalRV.QParamSpecPPM.CertifiedCallMetadata

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
open ShorPrintedShiftedCarry (certificate)
attribute [local irreducible] certificate loopCertificate

def exitScope (site : GExpr) : CitedCallSemantics.Scope :=
  ⟨addIndex site (mulIndex (.sub (.var "bits") (.lit 0)) (.lit 103)), []⟩

noncomputable def exitRecords (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off record : GExpr) : Cursor :=
  ⟨.add record (.mul (.sub (.var "bits") (.lit 0))
    (recordStep kind dim D R M cmap off record)), cmap⟩

theorem loop_exits (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.after = exitScope site ∧
      (loopCertificate kind dim D R M cmap off site record hs).packet.records =
        exitRecords kind dim D R M cmap off record := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)))
    (.add record (.mul (.sub (.var "k") (.lit 0))
      (recordStep kind dim D R M cmap off record)))
  refine CertifiedPacket.deriveLoopH_metadata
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
attribute [local irreducible] ShorPrintedShiftedMajorityClosed.called

theorem majority_exits (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (ShorPrintedShiftedMajorityClosed.called dim D R M cmap off site record hs).packet.after =
        exitScope site ∧
      (ShorPrintedShiftedMajorityClosed.called dim D R M cmap off site record hs).packet.records =
        exitRecords .maj dim D R M cmap off record := by
  have h := loop_exits .maj dim D R M cmap off site record hs
  constructor
  · unfold ShorPrintedShiftedMajorityClosed.called
    rw [CertifiedPacket.call_after, h.1]
    rfl
  · unfold ShorPrintedShiftedMajorityClosed.called
    rw [CertifiedPacket.call_records]
    exact h.2
#verify_clean loop_exits
#verify_clean majority_exits
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry

