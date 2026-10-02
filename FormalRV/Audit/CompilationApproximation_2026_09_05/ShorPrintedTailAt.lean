import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAtExits
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAdmission

/-! The actual printed QFT/readout suffix at arbitrary caller entries, with full approximation. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

def source : Circ := .seq ShorStatements.qftInvStmt ShorStatements.measurePhaseStmt
def target : QParamPPMAST := .app ShorPrintedActualQft.target ShorPrintedReadoutAt.target

noncomputable def certificate (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 34 130 s a off source target :=
  CertifiedPacket.seq (ShorPrintedQftAt.called dim D R M s a off hi hs)
    (ShorPrintedReadoutAt.afterPrefix dim D R M (ShorPrintedQftAt.called dim D R M s a off hi hs)
      (ShorPrintedQftAt.site_fresh dim D R M s a off hi hs)
      (ShorPrintedQftAt.names_empty dim D R M s a off hi hs) (by decide) (by decide))

theorem full_bounds (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (certificate dim D R M s a off hi hs).packet.bounds env =
      ⟨ShorQftError.phaseError ((GExpr.var "m").eval env []), 1, 1, 1⟩ := by
  rw [certificate, ShorPrintedReadoutAt.preserves_prefix_bounds, ShorPrintedQftAt.full_bounds]

#verify_clean certificate
#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt
