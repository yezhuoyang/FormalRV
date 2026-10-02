import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularAssembly
import FormalRV.QParamSpecPPM.CitedPacketCompiler

/-! Compiler correctness for the actual retained controlled modular-addition gadget. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

attribute [local irreducible] ShorModAdd.called ShorModCompare.called
  ShorModSubtract.called ShorModCtrlCompare.called copyFlag work

theorem conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D)
    (hx : ctrl < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hxf : ctrl ≠ flag) (hxc : ctrl ≠ control) (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 956 * bits + 63 ≤ R) (hrec : R + 2868 * bits + 189 ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  have hw := work_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hf hc hs hxf hxc hfc hcs hctrl hflag hcontrol hscratch hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  refine ⟨?_, hw, ?_⟩
  · clear hw
    qppm_solve_closed [context, parameters]
  · clear hw
    qppm_prepare_closed [context, parameters]

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 :=
  (called dim D R M).error_zero (by qppm_kernel_rfl) env

def compiled : CitedCompile.At Synthesis.truncate parentSource :=
  (CitedCompile.compile Synthesis.truncate parentSource).get (by qppm_kernel_rfl)

theorem compiler_correct (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D)
    (hx : ctrl < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hxf : ctrl ≠ flag) (hxc : ctrl ≠ control) (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 956 * bits + 63 ≤ R) (hrec : R + 2868 * bits + 189 ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 31 [] dim
        (parameters bits base N cst ctrl flag control scratch) 0 parentSource S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 142 [] dim
        (.lit D) (.lit R) (.lit M) (parameters bits base N cst ctrl flag control scratch)
        parentTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((called dim D R M).lo (parameters bits base N cst ctrl flag control scratch))
            ((called dim D R M).hi (parameters bits base N cst ctrl flag control scratch)))
          actual S J 0 := by
  have h := CitedPacketDraft.correct compiled
    (ShorLocalCallees.hadamardGenerated dim D R M).library
    ((called dim D R M).produced (parameters bits base N cst ctrl flag control scratch)
      (conditions dim D R M bits base N cst ctrl flag control scratch
        hdata hx hf hc hs hxf hxc hfc hcs hctrl hflag hcontrol hscratch hanc hrec hfit))
  simpa only [error_zero] using h.2

#verify_clean conditions
#verify_clean error_zero
#verify_clean compiled
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModular
