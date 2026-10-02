import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
import FormalRV.QParamSpecPPM.CertifiedFuel

/-! Append the actual retained QFT to a certified prefix without dropping any error component. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

noncomputable def afterPrefix (dim D R M : Nat) {sf tf : Nat} {s : Scope} {a : Cursor}
    {off : GExpr} {src : Circ} {target : QParamPPMAST}
    (lead : CertifiedPacket.Certificate (printedContext dim D R M) sf tf s a off src target)
    (hi : "i" ∉ lead.packet.after.next.freeVars [])
    (hs : "s" ∉ lead.packet.after.next.freeVars []) (hf : 33 ≤ sf) (ht : 129 ≤ tf) :
    CertifiedPacket.Certificate (printedContext dim D R M) sf tf
      lead.packet.after lead.packet.records off ShorStatements.qftInvStmt
        ShorPrintedActualQft.target :=
  CertifiedFuel.increase (called dim D R M lead.packet.after lead.packet.records off hi hs)
    (by qppm_kernel_rfl) hf ht

theorem composed_bounds (dim D R M : Nat) {sf tf : Nat} {s : Scope} {a : Cursor}
    {off : GExpr} {src : Circ} {target : QParamPPMAST}
    (lead : CertifiedPacket.Certificate (printedContext dim D R M) sf tf s a off src target)
    (hi : "i" ∉ lead.packet.after.next.freeVars [])
    (hs : "s" ∉ lead.packet.after.next.freeVars []) (hf : 33 ≤ sf) (ht : 129 ≤ tf)
    (env : VarEnv) :
    (CertifiedPacket.seq lead (afterPrefix dim D R M lead hi hs hf ht)).packet.bounds env =
      Bounds.seq (lead.packet.bounds env)
        ⟨ShorQftError.phaseError ((GExpr.var "m").eval env []), 1, 1, 1⟩ := by
  rw [CertifiedPacket.seq_bounds, afterPrefix, CertifiedFuel.increase_bounds, full_bounds]

#verify_clean afterPrefix
#verify_clean composed_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
