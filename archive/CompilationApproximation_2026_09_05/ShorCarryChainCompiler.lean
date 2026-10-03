import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChainConditions

/-! Compiler endpoints for both actual descending controlled carry parent calls. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChain

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def parentArgs : List GExpr := [.var "n", .var "base", .var "__cw", .var "__anc"]
def parentSource (kind : Kind) : Circ := .call (parentName kind) parentArgs MapExpr.idM
def parentTarget (kind : Kind) : QParamPPMAST := .call (parentName kind) parentArgs MapExpr.idM

def parentGadget (kind : Kind) : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == parentName kind)).get
    (by cases kind <;> qppm_kernel_rfl)

noncomputable def called (kind : Kind) (dim D R M : Nat) :
    CitedBackwardDraft.Draft (context dim D R M) 18 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (parentSource kind) (parentTarget kind) := by
  cases kind with
  | inverse =>
    exact CitedBackwardDraft.call (g := gadget .inverse) (pg := parentGadget .inverse)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft .inverse dim D R M)
  | unmajority =>
    exact CitedBackwardDraft.call (g := gadget .unmajority) (pg := parentGadget .unmajority)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft .unmajority dim D R M)

theorem called_conditions (kind : Kind) (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 103 * n ≤ R) (hrec : R + 309 * n ≤ M) (hfit : M < dim) :
    (called kind dim D R M).conditions (parameters n base control scratch) := by
  cases kind with
  | inverse =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, conditions .inverse dim D R M n base control scratch
      hdata hc hs hcs hctrl hscratch hanc hrec hfit⟩
    all_goals first | qppm_kernel_rfl | decide
  | unmajority =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, conditions .unmajority dim D R M n base control scratch
      hdata hc hs hcs hctrl hscratch hanc hrec hfit⟩
    all_goals first | qppm_kernel_rfl | decide

theorem called_error_zero (kind : Kind) (dim D R M : Nat) (env : VarEnv) :
    ((called kind dim D R M).bounds env).error = 0 := by
  cases kind with
  | inverse => exact error_zero .inverse dim D R M env
  | unmajority => exact error_zero .unmajority dim D R M env

noncomputable def generated (kind : Kind) (dim D R M : Nat) :
    CitedBackwardDraft.Generated (context dim D R M) ShorCompileStages.rawGs 18
      (parentSource kind) where
  compiled := (CitedCompile.compile Synthesis.truncate (parentSource kind)).get
    (by cases kind <;> qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := called kind dim D R M

theorem compiler_correct (kind : Kind) (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 103 * n ≤ R) (hrec : R + 309 * n ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 18 [] dim
        (parameters n base control scratch) 0 (parentSource kind) S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n base control scratch)
        (parentTarget kind) = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((called kind dim D R M).lo (parameters n base control scratch))
            ((called kind dim D R M).hi (parameters n base control scratch))) actual S J 0 := by
  have h := (generated kind dim D R M).correct (parameters n base control scratch)
    (called_conditions kind dim D R M n base control scratch
      hdata hc hs hcs hctrl hscratch hanc hrec hfit)
  simpa only [generated, called_error_zero] using h.2

#verify_clean called
#verify_clean called_conditions
#verify_clean called_error_zero
#verify_clean generated
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryChain
