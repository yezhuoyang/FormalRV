import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntrySwap
import FormalRV.QParamSpecPPM.CertifiedLoopSuccess
import FormalRV.QParamSpecPPM.CertifiedLoopBounds

/-! The actual printed QFT reversal loop, preserving the caller's allocation entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext printedGs)

def hi : GExpr := .div (.var "m") (.lit 2)
def leaf : Circ := .call "swapW" ShorQftEntrySwap.args MapExpr.idM
def targetLeaf : QParamPPMAST := .call "swapW" ShorQftEntrySwap.args MapExpr.idM

def count : CitedScopeSummary.Summary printedGs 126 ⟨.lit 0, []⟩ targetLeaf :=
  CitedScopeSummary.Summary.call (pg := ShorQftEntrySwap.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (ShorQftEntrySwap.scope ⟨.lit 0, []⟩)

theorem width_same (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) :
    (ShorQftEntrySwap.called dim D R M s a off).width = count.records := by
  qppm_kernel_rfl

noncomputable def child (dim D R M : Nat) (off : GExpr) (s : Scope) (a : Cursor) :=
  some (ShorQftEntrySwap.called dim D R M s a off)

theorem hygiene (site : GExpr) (hs : "i" ∉ site.freeVars []) :
    loopLayoutOK "i" (.lit 0) site (.lit 9) = true := by
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]

theorem footprint : loopFootprint "i" hi count.after.next = some (.lit 9) := by
  qppm_kernel_rfl

theorem bounded : (FormalRV.QParam.ExprBounds.upperBound "i" hi count.records).isSome =
    true := by qppm_kernel_rfl

noncomputable def build (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := s) (r0 := a) false "i" (.lit 0) hi count
    (child dim D R M off)

theorem builds (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "i" ∉ s.next.freeVars []) :
    (build dim D R M s a off).isSome = true := by
  unfold build
  refine CertifiedPacket.deriveLoop_isSome "i" (.lit 0) hi count
    (child dim D R M off) (.lit 9) footprint (hygiene s.next hs) _ rfl
    (width_same ..) ?_
  rw [width_same]
  exact bounded

noncomputable def certificate (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "i" ∉ s.next.freeVars []) :=
  (build dim D R M s a off).get (builds dim D R M s a off hs)

theorem unit_bounds (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hs : "i" ∉ s.next.freeVars []) (env : VarEnv) :
    (certificate dim D R M s a off hs).packet.bounds env = Bounds.exact := by
  have hb : ∀ s a, (FormalRV.QParam.ExprBounds.upperBound "i" hi
      (ShorQftEntrySwap.called dim D R M s a off).width).isSome = true := by
    intro s a
    rw [width_same]
    exact bounded
  trans Bounds.loop (fun _ ↦ Bounds.exact) (hi.eval env [] - 0)
  · exact CertifiedPacket.deriveLoop_bounds (ctx := printedContext dim D R M)
      (sf := 30) (tf := 126) (s0 := s) (r0 := a) false "i" (.lit 0) hi count
      (child dim D R M off) (.lit 9) footprint (hygiene s.next hs) _ rfl
      (width_same ..) (hb ..) (certificate dim D R M s a off hs)
      (Option.some_get _).symm env
  · exact Bounds.loop_exact _ _ (fun _ ↦ rfl)

#verify_clean count
#verify_clean width_same
#verify_clean hygiene
#verify_clean footprint
#verify_clean bounded
#verify_clean builds
#verify_clean certificate
#verify_clean unit_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversal
