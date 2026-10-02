import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoopConditions

/-! Compiler correctness for the actual retained register-reversal parent call. Its loop
certificate composes the local swap witnesses and keeps a symbolic register size. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoop

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def parentArgs : List GExpr :=
  [.var "n", .var "oA", .var "oB", .var "__cw", .var "__anc"]

def parentSource : Circ := .call "!ctl!revRegSwap" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!revRegSwap" parentArgs MapExpr.idM

def parentGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!revRegSwap")).get
    (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 18 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) parentSource parentTarget :=
  CitedCallDraft.call (g := gadget) (pg := parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)

theorem called_conditions (dim D R M n a b control : Nat)
    (ha : a + n ≤ D) (hb : b + n ≤ D) (hc : control < D)
    (hab : a + n ≤ b ∨ b + n ≤ a)
    (hca : control < a ∨ a + n ≤ control) (hcb : control < b ∨ b + n ≤ control)
    (hanc : D + 61 * n ≤ R) (hrec : R + 183 * n ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters n a b control) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    conditions dim D R M n a b control ha hb hc hab hca hcb hanc hrec hfit⟩
  all_goals first | qppm_kernel_rfl | decide

theorem called_error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 := error_zero dim D R M env

noncomputable def generated (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 18 parentSource where
  compiled := (CitedCompile.compile Synthesis.truncate parentSource).get (by qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := called dim D R M

theorem compiler_correct (dim D R M n a b control : Nat)
    (ha : a + n ≤ D) (hb : b + n ≤ D) (hc : control < D)
    (hab : a + n ≤ b ∨ b + n ≤ a)
    (hca : control < a ∨ a + n ≤ control) (hcb : control < b ∨ b + n ≤ control)
    (hanc : D + 61 * n ≤ R) (hrec : R + 183 * n ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 18 [] dim
        (parameters n a b control) 0 parentSource S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n a b control) parentTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((called dim D R M).lo (parameters n a b control))
            ((called dim D R M).hi (parameters n a b control))) actual S J 0 := by
  have h := (generated dim D R M).correct (parameters n a b control)
    (called_conditions dim D R M n a b control ha hb hc hab hca hcb hanc hrec hfit)
  simpa only [generated, called_error_zero] using h.2

#verify_clean called
#verify_clean called_conditions
#verify_clean called_error_zero
#verify_clean generated
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSwapLoop
