import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularWorkAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] work ShorShiftedCondAdd.called

theorem physical_admission (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hv : "b" ∉ value.freeVars []) (hn : "b" ∉ modulus.freeVars [])
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars []) (hsk : "k" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hw : (GExpr.var "w").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 956 * (GExpr.var "bits").eval env [] + 63 ≤ R)
    (hrec : R + record.eval env [] + 2868 * (GExpr.var "bits").eval env [] + 189 ≤ M)
    (hfit : M < dim) :
    (called value modulus dim D R M cmap off site record hv hn hsb hsk).packet.conditions
      env := by
  have h := work_admission value modulus dim D R M cmap off site record env
    hv hn hob hok hsb hsk hrb hrk hw hdata hanc hrec hfit
  have binders : gadget.body.loopBinders = [] := by qppm_kernel_rfl
  have capture : SourceScopedSubstitution.avoidsCheck
      (gadget.params.zip (args value modulus)) gadget.body = true := by
    simp [SourceScopedSubstitution.avoidsCheck, binders]
  unfold called
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    capture, by qppm_kernel_rfl, by decide, ?_⟩
  change (empty dim D R M cmap off site record).packet.conditions env ∧
    (work value modulus dim D R M cmap off site record hv hn hsb hsk).packet.conditions env ∧
    (empty dim D R M cmap off site record).packet.hi env =
      (work value modulus dim D R M cmap off site record hv hn hsb hsk).packet.lo env
  refine ⟨?_, h, ?_⟩
  · change D ≤ R + record.eval env [] ∧ R + record.eval env [] ≤ M ∧ M < dim
    exact ⟨by omega, by omega, hfit⟩
  · unfold work
    change R + record.eval env [] =
      (ShorShiftedCondAdd.called value dim D R M cmap off site record hv hsb hsk).packet.lo env
    exact (ShorShiftedCondAdd.intervals value dim D R M cmap off site record hv hsb hsk env).1.symm

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
