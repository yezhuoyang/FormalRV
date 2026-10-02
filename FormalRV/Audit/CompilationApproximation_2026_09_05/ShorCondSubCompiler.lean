import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubSuffix

/-! Compiler endpoint for the actual controlled conditional-subtraction parent. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def source : Circ := .seq prepSource
  (.seq ShorCondAdd.adderSource prepSource)

def target : QParamPPMAST := .app prepTarget
  (.app ShorCondAdd.adderTarget prepTarget)

noncomputable def draft (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 22 132
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  CitedCallDraft.seq (prepFirst dim D R M)
    (CitedCallDraft.seq (middle dim D R M) (prepLast dim D R M))

def additionSource : Circ := .call "!ctl!condAdd" args MapExpr.idM

def additionTarget : QParamPPMAST := .call "!ctl!condAdd" args MapExpr.idM

noncomputable def addition (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) additionSource additionTarget :=
  CitedCallDraft.callWithBodies (g := ShorCondAdd.gadget) (pg := ShorCondAdd.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!condSub").get (by qppm_kernel_rfl)

theorem body_pin : gadget.body = additionSource := by qppm_kernel_rfl

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!condSub")).get
    (by qppm_kernel_rfl)

def parentArgs : List GExpr :=
  [.var "bits", .var "base", .var "N", .var "flag", .var "__cw", .var "__anc"]

def parentSource : Circ := .call "!ctl!condSub" parentArgs MapExpr.idM

def parentTarget : QParamPPMAST := .call "!ctl!condSub" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 24 134
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) parentSource parentTarget :=
  CitedCallDraft.callWithBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (addition dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem draft_conditions (dim D R M : Nat) (env : VarEnv) :
    (draft dim D R M).conditions env =
      ((prepFirst dim D R M).conditions env ∧
        ((middle dim D R M).conditions env ∧ (prepLast dim D R M).conditions env ∧
          (middle dim D R M).hi env = (prepLast dim D R M).lo env) ∧
        (prepFirst dim D R M).hi env = (middle dim D R M).lo env) := by
  qppm_kernel_rfl

-- Reuse stage proofs without unfolding their generated condition predicates.
attribute [local irreducible] prepFirst middle prepLast

theorem conditions (dim D R M bits base N flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 248 * bits ≤ R) (hrec : R + 744 * bits ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters bits base N flag control scratch) := by
  have hpAnc : D + 21 * bits ≤ R := by omega
  have hpRec : R + 63 * bits ≤ M := by omega
  have hmAnc : D + 227 * bits ≤ R := by omega
  have hmRec : R + 681 * bits ≤ M := by omega
  have hfirst := prefix_conditions dim D R M bits base N flag control scratch
    hdata hf hc hfc hflag hcontrol hpAnc hpRec hfit
  have hmiddle := middle_conditions dim D R M bits base N flag control scratch
    hdata hc hs hcs hcontrol hscratch hmAnc hmRec hfit
  have hlast := suffix_conditions dim D R M bits base N flag control scratch
    hdata hf hc hfc hflag hcontrol hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  rw [draft_conditions]
  refine ⟨hfirst, ⟨hmiddle, hlast, ?_⟩, ?_⟩
  · clear hfirst hmiddle hlast
    qppm_prepare_closed [context, parameters]
  · clear hfirst hmiddle hlast
    qppm_prepare_closed [context, parameters]

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 :=
  (called dim D R M).error_zero (by qppm_kernel_rfl) env

def compiled : CitedCompile.At Synthesis.truncate parentSource :=
  (CitedCompile.compile Synthesis.truncate parentSource).get (by qppm_kernel_rfl)

theorem compiler_correct (dim D R M bits base N flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 248 * bits ≤ R) (hrec : R + 744 * bits ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 24 [] dim
        (parameters bits base N flag control scratch) 0 parentSource S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 134 [] dim
        (.lit D) (.lit R) (.lit M) (parameters bits base N flag control scratch)
        parentTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((called dim D R M).lo (parameters bits base N flag control scratch))
            ((called dim D R M).hi (parameters bits base N flag control scratch)))
          actual S J 0 := by
  have h := CitedCompilerCorrectness.correct compiled
    (ShorLocalCallees.hadamardGenerated dim D R M).library
    ((called dim D R M).checked (parameters bits base N flag control scratch)
      (conditions dim D R M bits base N flag control scratch
        hdata hf hc hs hfc hcs hflag hcontrol hscratch hanc hrec hfit))
  simpa only [error_zero] using h.2

#verify_clean draft
#verify_clean addition
#verify_clean body_pin
#verify_clean called
#verify_clean draft_conditions
#verify_clean conditions
#verify_clean error_zero
#verify_clean compiled
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub



