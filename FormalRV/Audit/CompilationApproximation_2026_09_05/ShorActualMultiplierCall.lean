import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierFresh
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplierSyntax

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplier
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorShiftedMultiplierSyntax (gadget targetGadget)
open ShorShiftedMultiplierLayout
attribute [local irreducible] ShorShiftedMultiplierLoop.certificateAt

noncomputable def called (actual : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (ha : "b" ∉ actual.freeVars [])
    (haw : "w" ∉ actual.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 39 148
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!modMulConst" (args actual) MapExpr.idM)
      (.call "!ctl!modMulConst" (args actual) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorShiftedMultiplierLoop.certificateAt (value actual) (.var "N") dim D R M cmap
      off site record (value_fresh actual ha) (by decide) (loop_hygiene site hw)
      (inside_site_fresh "b" site (by decide) (by decide) hb)
      (inside_site_fresh "k" site (by decide) (by decide) hk))
    rfl rfl (source_pin actual).symm (target_pin actual site haw hw).symm

#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplier
