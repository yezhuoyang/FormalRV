import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderConditions

/-! Actual controlled adder assembled from retained ascending and descending parent calls. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdder

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)
open ShorMajorityChain (parameters parentArgs)

noncomputable def first (dim D R M : Nat) := ShorMajorityChain.called dim D R M

noncomputable def last (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 18 128
      (first dim D R M).after (first dim D R M).records (.lit 0)
      (ShorCarryChain.parentSource .unmajority) (ShorCarryChain.parentTarget .unmajority) :=
  CitedCallDraft.ofBackward (ShorAdderTail.called dim D R M)

def source : Circ :=
  .seq ShorMajorityChain.parentSource (ShorCarryChain.parentSource .unmajority)

def target : QParamPPMAST :=
  .app ShorMajorityChain.parentTarget (ShorCarryChain.parentTarget .unmajority)

noncomputable def draft (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 19 129
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  CitedCallDraft.seq (first dim D R M) (last dim D R M)

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!adder").get (by qppm_kernel_rfl)

theorem body_pin : gadget.body = source := by qppm_kernel_rfl

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!adder")).get
    (by qppm_kernel_rfl)

def parentSource : Circ := .call "!ctl!adder" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!adder" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 20 130
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) parentSource parentTarget :=
  CitedCallDraft.call (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)

theorem conditions (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 206 * n ≤ R) (hrec : R + 618 * n ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters n base control scratch) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try first | qppm_kernel_rfl | decide
  refine ⟨ShorMajorityChain.called_conditions dim D R M n base control scratch
    hdata hc hs hcs hctrl hscratch (by omega) (by omega) hfit,
    ShorAdderTail.conditions dim D R M n base control scratch
      hdata hc hs hcs hctrl hscratch hanc hrec hfit, ?_⟩
  change R + 0 + _ * (n - 0) = R + (0 + (n - 0) * _)
  simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add, Nat.mul_comm]
  qppm_kernel_rfl

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 :=
  (called dim D R M).error_zero (by qppm_kernel_rfl) env

def compiled : CitedCompile.At Synthesis.truncate parentSource :=
  (CitedCompile.compile Synthesis.truncate parentSource).get (by qppm_kernel_rfl)

theorem compiler_correct (dim D R M n base control scratch : Nat)
    (hdata : base + 2 * n < D) (hc : control < D) (hs : scratch < D)
    (hcs : control ≠ scratch)
    (hctrl : control < base ∨ base + 2 * n < control)
    (hscratch : scratch < base ∨ base + 2 * n < scratch)
    (hanc : D + 206 * n ≤ R) (hrec : R + 618 * n ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 20 [] dim
        (parameters n base control scratch) 0 parentSource S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 130 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n base control scratch)
        parentTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((called dim D R M).lo (parameters n base control scratch))
            ((called dim D R M).hi (parameters n base control scratch))) actual S J 0 := by
  have h := CitedCompilerCorrectness.correct compiled
    (ShorLocalCallees.hadamardGenerated dim D R M).library
    ((called dim D R M).checked (parameters n base control scratch)
      (conditions dim D R M n base control scratch
        hdata hc hs hcs hctrl hscratch hanc hrec hfit))
  simpa only [error_zero] using h.2

#verify_clean last
#verify_clean draft
#verify_clean body_pin
#verify_clean called
#verify_clean conditions
#verify_clean error_zero
#verify_clean compiled
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdder
