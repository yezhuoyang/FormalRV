import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwapConditions

/-! Actual retained accumulator-swap parent compiler endpoint. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwap

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def parentArgs : List GExpr := [.var "bits", .var "__cw", .var "__anc"]
def parentSource : Circ := .call "!ctl!swapAccMult" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!swapAccMult" parentArgs MapExpr.idM

def parentGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!swapAccMult")).get
    (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 18 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) parentSource parentTarget :=
  CitedCallDraft.call (g := gadget) (pg := parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)

theorem called_conditions (dim D R M bits control : Nat)
    (hdata : 3 + 3 * bits ≤ D) (hc : control < D)
    (hctrl : control < 3 ∨ 3 + 3 * bits ≤ control)
    (hanc : D + 61 * bits ≤ R) (hrec : R + 183 * bits ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters bits control) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    conditions dim D R M bits control hdata hc hctrl hanc hrec hfit⟩
  all_goals first | qppm_kernel_rfl | decide

theorem called_error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 := error_zero dim D R M env

noncomputable def generated (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 18 parentSource where
  compiled := (CitedCompile.compile Synthesis.truncate parentSource).get (by qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := called dim D R M

theorem compiler_correct (dim D R M bits control : Nat)
    (hdata : 3 + 3 * bits ≤ D) (hc : control < D)
    (hctrl : control < 3 ∨ 3 + 3 * bits ≤ control)
    (hanc : D + 61 * bits ≤ R) (hrec : R + 183 * bits ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 18 [] dim (parameters bits control) 0 parentSource S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters bits control) parentTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((called dim D R M).lo (parameters bits control))
            ((called dim D R M).hi (parameters bits control))) actual S J 0 := by
  have h := (generated dim D R M).correct (parameters bits control)
    (called_conditions dim D R M bits control hdata hc hctrl hanc hrec hfit)
  simpa only [generated, called_error_zero] using h.2

#verify_clean called
#verify_clean called_conditions
#verify_clean called_error_zero
#verify_clean generated
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAccSwap
