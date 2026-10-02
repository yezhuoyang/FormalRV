import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierFresh
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierSyntax

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorShiftedMultiplierSyntax
open ShorShiftedMultiplierLayout
attribute [local irreducible] ShorShiftedMultiplierLoop.certificateAt

noncomputable def called (inverse : Bool) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 39 148
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!modMulConst" (args inverse) MapExpr.idM)
      (.call "!ctl!modMulConst" (args inverse) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorShiftedMultiplierLoop.certificateAt (value inverse) (.var "N") dim D R M cmap
      off site record (value_fresh inverse) (by decide) (loop_hygiene site hw)
      (inside_site_fresh "b" site (by decide) (by decide) hb)
      (inside_site_fresh "k" site (by decide) (by decide) hk))
    rfl rfl (source_pin inverse).symm (target_pin inverse site hw).symm

theorem capture (inverse : Bool) :
    SourceScopedSubstitution.avoidsCheck (gadget.params.zip (args inverse)) gadget.body =
      true := by
  cases inverse <;> qppm_kernel_rfl

#verify_clean called
#verify_clean capture
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
