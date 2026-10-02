import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwapCompiler

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] ShorShiftedSwapLoop.certificateAt

def args : List GExpr :=
  [.var "bits", ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

theorem source_pin : ScopedCallBoundary.sourceBody ShorAccSwap.gadget args =
    .forRange "s" (.lit 0) (.var "bits") ShorShiftedSwapLoop.leaf := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) (hs : "s" ∉ site.freeVars []) :
    ScopedCallBoundary.targetBody ShorAccSwap.parentGadget args site =
      .forRange "s" (.lit 0) (.var "bits") ShorShiftedSwapLoop.targetLeaf := by
  have hp : ShorAccSwap.parentGadget.params = ["bits", "__cw", "__anc"] := by
    qppm_kernel_rfl
  have hb : ShorAccSwap.parentGadget.body = ShorAccSwap.target := by qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [hp, hb]
  simp [ShorAccSwap.target, ShorAccSwap.targetBody, ShorAccSwap.args,
    QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder, args,
    ShorShiftedSwapLoop.targetLeaf, ShorShiftedSwapLeaf.args,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch,
    FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, MapExpr.idM, MapExpr.freeVars, MapExpr.subst, hs]

noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 33 144
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!swapAccMult" args MapExpr.idM)
      (.call "!ctl!swapAccMult" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := ShorAccSwap.gadget) (pg := ShorAccSwap.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorShiftedSwapLoop.certificateAt dim D R M cmap off site record hs)
    rfl rfl source_pin.symm (target_pin site hs).symm

#verify_clean source_pin
#verify_clean target_pin
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCall
