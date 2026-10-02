import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardExits
import FormalRV.QParamSpecPPM.CertifiedExplicitExits

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedReadout (printedContext)
open ShorPrintedShiftedForwardCarry (exitScope exitRecords majority_exits)
open ShorPrintedShiftedDescendingClosed (args)
attribute [local irreducible] ShorPrintedShiftedMajorityClosed.called
  ShorPrintedShiftedDescendingClosed.called

theorem next_fresh (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    "k" ∉ (exitScope site).next.freeVars [] := by
  unfold exitScope ScopedCalls.addIndex
  split <;> simp_all [ScopedCalls.mulIndex, FormalRV.Symbolic.NExpr.freeVars]

noncomputable def first (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :=
  CertifiedPacket.withExits
    (ShorPrintedShiftedMajorityClosed.called dim D R M cmap off site record hs)
    (exitScope site) (exitRecords .maj dim D R M cmap off record)
    (majority_exits dim D R M cmap off site record hs).1
    (majority_exits dim D R M cmap off site record hs).2

noncomputable def second (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :=
  ShorPrintedShiftedDescendingClosed.called .unmajority dim D R M cmap off (exitScope site).next
    (exitRecords .maj dim D R M cmap off record).base (next_fresh site hs)

noncomputable def body (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :=
  CertifiedPacket.seq (first dim D R M cmap off site record hs)
    (second dim D R M cmap off site record hs)

attribute [local irreducible] body
def gadget : GadgetDef :=
  (FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl.find "!ctl!adder").get
    (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (ShorPrintedReadout.printedGs.find? (fun g => g.name == "!ctl!adder")).get
    (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (printedContext dim D R M) 20 2053
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!adder" args MapExpr.idM) (.call "!ctl!adder" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M cmap off site record hs)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean next_fresh
#verify_clean first
#verify_clean second
#verify_clean body
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
