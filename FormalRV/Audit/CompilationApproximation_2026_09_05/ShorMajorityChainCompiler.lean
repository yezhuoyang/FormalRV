import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChainConditions

/-! Compiler endpoints for the actual head-first majority parent call. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChain

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def parentArgs : List GExpr := [.var "n", .var "base", .var "__cw", .var "__anc"]
def parentSource : Circ := .call "!ctl!majChain" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!majChain" parentArgs MapExpr.idM

def parentGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!majChain")).get
    (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 18 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (parentSource) (parentTarget) :=
  CitedCallDraft.call (g := gadget) (pg := parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)

theorem called_conditions (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 103 * n ≤ R) (hrec : R + 309 * n ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters n base control scratch) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, conditions dim D R M n base control scratch
    hdata hc hs hcs hctrl hscratch hanc hrec hfit⟩
  all_goals first | qppm_kernel_rfl | decide

theorem called_error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 := error_zero dim D R M env

noncomputable def generated (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 18
      (parentSource) where
  compiled := (CitedCompile.compile Synthesis.truncate (parentSource)).get
    (by qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := called dim D R M

theorem exit_cursors (dim D R M : Nat) :
    (called dim D R M).after =
      ⟨.mul (.sub (.var "n") (.lit 0)) (.lit 103), []⟩ ∧
    (called dim D R M).records =
      ⟨.add (.lit 0) (.mul (.sub (.var "n") (.lit 0))
        (ToCirc.recordPitch "k" (.var "n") (summary inside).records)), []⟩ := by
  constructor <;> qppm_kernel_rfl

theorem record_pitch_value (env : VarEnv) :
    (ToCirc.recordPitch "k" (.var "n") (summary inside).records).eval env [] = 309 := by
  qppm_kernel_rfl

theorem compiler_correct (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 103 * n ≤ R) (hrec : R + 309 * n ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 18 [] dim
        (parameters n base control scratch) 0 (parentSource) S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n base control scratch)
        (parentTarget) = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((called dim D R M).lo (parameters n base control scratch))
            ((called dim D R M).hi (parameters n base control scratch))) actual S J 0 := by
  have h := (generated dim D R M).correct (parameters n base control scratch)
    (called_conditions dim D R M n base control scratch
      hdata hc hs hcs hctrl hscratch hanc hrec hfit)
  simpa only [generated, called_error_zero] using h.2

#verify_clean called
#verify_clean called_conditions
#verify_clean called_error_zero
#verify_clean generated
#verify_clean exit_cursors
#verify_clean record_pitch_value
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMajorityChain
