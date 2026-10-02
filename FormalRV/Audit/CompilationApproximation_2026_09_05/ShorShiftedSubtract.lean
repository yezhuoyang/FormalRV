import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAddAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAddScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] ShorShiftedFlagCondAdd.called

def complement (value : GExpr) : GExpr := .sub (.pow (.lit 2) (.var "bits")) value

theorem complement_fresh (value : GExpr) (hv : "b" ∉ value.freeVars []) :
    "b" ∉ (complement value).freeVars [] := by
  simp [complement, FormalRV.Symbolic.NExpr.freeVars, hv]

def args (value : GExpr) : List GExpr :=
  [.var "bits", .lit 2, value, .lit 1,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

def gadget : GadgetDef :=
  (FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl.find "!ctl!condSub").get
    (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g => g.name == "!ctl!condSub")).get
    (by qppm_kernel_rfl)

noncomputable def called (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 30 140
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!condSub" (args value) MapExpr.idM)
      (.call "!ctl!condSub" (args value) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorShiftedFlagCondAdd.called (complement value) dim D R M cmap off site record
      (complement_fresh value hv) hb hk)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem physical_admission (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) (hv : "b" ∉ value.freeVars [])
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars []) (hsk : "k" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 248 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 744 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (called value dim D R M cmap off site record hv hsb hsk).packet.conditions env := by
  have h := ShorShiftedFlagCondAdd.physical_admission (complement value) dim D R M cmap
    off site record env (complement_fresh value hv) hob hok hsb hsk hrb hrk
    hdata hanc hrec hfit
  have binders : gadget.body.loopBinders = [] := by qppm_kernel_rfl
  have capture : SourceScopedSubstitution.avoidsCheck
      (gadget.params.zip (args value)) gadget.body = true := by
    simp [SourceScopedSubstitution.avoidsCheck, binders]
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    capture, by qppm_kernel_rfl, by decide, h⟩

theorem isExact (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  exact ShorShiftedFlagCondAdd.isExact (complement value) dim D R M cmap off site record
    (complement_fresh value hv) hb hk

theorem error_zero (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    ((called value dim D R M cmap off site record hv hb hk).packet.bounds env).error = 0 :=
  (called value dim D R M cmap off site record hv hb hk).packet.error_zero
    (isExact value dim D R M cmap off site record hv hb hk) env

#verify_clean complement_fresh
#verify_clean called
#verify_clean physical_admission
#verify_clean isExact
#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
