import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryLoopConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedDescendingClosed
import FormalRV.QParamSpecPPM.CertifiedBackwardMetadata
import FormalRV.QParamSpecPPM.CertifiedCallMetadata

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
open ShorPrintedShiftedCarry (certificate)
attribute [local irreducible] certificate loopCertificate

def exitScope (site : GExpr) : CitedCallSemantics.Scope :=
  ⟨addIndex site (mulIndex (.var "bits") (.lit 103)), []⟩

noncomputable def exitRecords (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off record : GExpr) : Cursor :=
  ⟨.add record (.mul (.var "bits")
    (recordStep kind dim D R M cmap off record)), cmap⟩

theorem loop_exits (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.after = exitScope site ∧
      (loopCertificate kind dim D R M cmap off site record hs).packet.records =
        exitRecords kind dim D R M cmap off record := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (.var "k") (.lit 103)))
    (.add record (.mul (.var "k")
      (recordStep kind dim D R M cmap off record)))
  refine CertifiedBackwardLocal.deriveLoop_metadata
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
attribute [local irreducible] ShorPrintedShiftedDescendingClosed.called

theorem descending_exits (kind : ShorCarryChain.Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (ShorPrintedShiftedDescendingClosed.called kind
      dim D R M cmap off site record hs).packet.after =
        exitScope site ∧
      (ShorPrintedShiftedDescendingClosed.called kind
        dim D R M cmap off site record hs).packet.records =
        exitRecords (ShorPrintedShiftedDescendingClosed.leafKind kind)
          dim D R M cmap off record := by
  have h := loop_exits (ShorPrintedShiftedDescendingClosed.leafKind kind)
    dim D R M cmap off site record hs
  constructor
  · unfold ShorPrintedShiftedDescendingClosed.called
    rw [CertifiedPacket.call_after]
    change (⟨(loopCertificate (ShorPrintedShiftedDescendingClosed.leafKind kind)
      dim D R M cmap off site record hs).packet.after.next, []⟩ :
      CitedCallSemantics.Scope) = exitScope site
    rw [h.1]
    rfl
  · unfold ShorPrintedShiftedDescendingClosed.called
    rw [CertifiedPacket.call_records]
    exact h.2

#verify_clean loop_exits
#verify_clean descending_exits
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
