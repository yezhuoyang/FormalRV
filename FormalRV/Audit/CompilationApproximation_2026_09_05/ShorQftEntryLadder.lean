import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryParts
import FormalRV.QParamSpecPPM.CertifiedControlledDropLoopRules
import FormalRV.QParamSpecPPM.CertifiedControlledDropLoopWidth

/-! One printed QFT row: approximate controlled rotations followed by a checked Hadamard. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLadder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext printedGs)

def rung : Circ := .ctrl (.add (.lit 0) (.var "s"))
  (.Rz (.add (.lit 0) (.var "i")) (.sub (.var "i") (.var "s")))

def source : Circ :=
  .seq (.forRange "s" (.lit 0) (.var "i") rung) ShorQftEntryParts.hSource

def target : QParamPPMAST := .app
  (.forRange "s" (.lit 0) (.var "i") CertifiedControlledDrop.target) ShorQftEntryParts.hTarget

theorem hygiene (site : GExpr) (hs : "s" ∉ site.freeVars []) :
    loopLayoutOK "s" (.lit 0) site (.lit 0) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]

noncomputable def ladder (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) :=
  CertifiedControlledDropLoop.certificate (printedContext dim D R M) 26 121 s a off
    "s" (.lit 0) (.var "i") (.add (.lit 0) (.var "s")) (.add (.lit 0) (.var "i"))
    (.sub (.var "i") (.var "s")) (hygiene s.next hs)

noncomputable def body (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) :=
  CertifiedPacket.seq (ladder dim D R M s a off hs)
    (ShorQftEntryParts.hadamard dim D R M (ladder dim D R M s a off hs).packet.after
      (ladder dim D R M s a off hs).packet.records off)

def scopedBody : QParamPPMAST × GExpr × AMap :=
  (inlineAt printedGs 126 (.lit 0) [] target).get (by qppm_kernel_rfl)

def count : CitedScopeSummary.Summary printedGs 126 ⟨.lit 0, []⟩ target where
  out := scopedBody.1
  after := ⟨scopedBody.2.1, scopedBody.2.2⟩
  records := mWidth scopedBody.1
  scope := by qppm_kernel_rfl
  width := rfl

theorem width_same (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) :
    (body dim D R M s a off hs).width = count.records := by
  change GExpr.add (ladder dim D R M s a off hs).width _ = count.records
  unfold ladder
  rw [CertifiedControlledDropLoop.width]
  qppm_kernel_rfl

theorem bounds (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (body dim D R M s a off hs).packet.bounds env = Bounds.seq
      (Bounds.loop (fun j ↦ ⟨RzTruncationPacket.error
        ((GExpr.var "i").eval env [] - j), 1, 1, 1⟩) ((GExpr.var "i").eval env []))
      Bounds.exact := by
  change Bounds.seq ((ladder dim D R M s a off hs).packet.bounds env) Bounds.exact = _
  unfold ladder
  rw [CertifiedControlledDropLoop.bounds]
  simp [printedContext, ShorLocalCallees.context, nexpr_eval]

#verify_clean hygiene
#verify_clean ladder
#verify_clean body
#verify_clean count
#verify_clean width_same
#verify_clean bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryLadder
