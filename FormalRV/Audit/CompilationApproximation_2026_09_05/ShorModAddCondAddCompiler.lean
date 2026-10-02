import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddSuffix

/-! Compiler endpoint for the modular caller's actual conditional-addition child. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def source : Circ := .seq prepSource
  (.seq adderSource prepSource)

def target : QParamPPMAST := .app prepTarget
  (.app adderTarget prepTarget)

attribute [local irreducible] prepFirst middle prepLast

noncomputable def draft (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 27 137
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  CitedCallDraft.seq (prepFirst dim D R M)
    (CitedCallDraft.seq (middle dim D R M) (prepLast dim D R M))

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!condAdd").get (by qppm_kernel_rfl)

theorem body_pin : source = ScopedCallBoundary.sourceBody gadget prepArgs := by
  qppm_kernel_rfl

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!condAdd")).get
    (by qppm_kernel_rfl)

def parentArgs : List GExpr := prepArgs
def parentSource : Circ := .call "!ctl!condAdd" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!condAdd" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 28 138
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) parentSource parentTarget :=
  CitedCallDraft.callWithBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)
    body_pin (by qppm_kernel_rfl)

theorem draft_conditions (dim D R M : Nat) (env : VarEnv) :
    (draft dim D R M).conditions env =
      ((prepFirst dim D R M).conditions env ∧
        ((middle dim D R M).conditions env ∧ (prepLast dim D R M).conditions env ∧
          (middle dim D R M).hi env = (prepLast dim D R M).lo env) ∧
        (prepFirst dim D R M).hi env = (middle dim D R M).lo env) := by
  qppm_kernel_rfl


theorem conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : ctrl < D) (hc : control < D) (hs : scratch < D)
    (hxc : ctrl ≠ control) (hcs : control ≠ scratch)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 248 * bits ≤ R) (hrec : R + 744 * bits ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  have hpAnc : D + 21 * bits ≤ R := by omega
  have hpRec : R + 63 * bits ≤ M := by omega
  have hmAnc : D + 227 * bits ≤ R := by omega
  have hmRec : R + 681 * bits ≤ M := by omega
  have hfirst := prefix_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hc hxc hctrl hcontrol hpAnc hpRec hfit
  have hmiddle := middle_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hc hs hcs hcontrol hscratch hmAnc hmRec hfit
  have hlast := suffix_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hc hxc hctrl hcontrol hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  rw [draft_conditions]
  refine ⟨hfirst, ⟨hmiddle, hlast, ?_⟩, ?_⟩
  · clear hfirst hmiddle hlast
    qppm_prepare_closed [context, parameters]
    all_goals omega
  · clear hfirst hmiddle hlast
    qppm_prepare_closed [context, parameters]
    all_goals omega

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 :=
  (called dim D R M).error_zero (by qppm_kernel_rfl) env

def compiled : CitedCompile.At Synthesis.truncate parentSource :=
  (CitedCompile.compile Synthesis.truncate parentSource).get (by qppm_kernel_rfl)

theorem compiler_correct (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : ctrl < D) (hc : control < D) (hs : scratch < D)
    (hxc : ctrl ≠ control) (hcs : control ≠ scratch)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 248 * bits ≤ R) (hrec : R + 744 * bits ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 28 [] dim
        (parameters bits base N cst ctrl flag control scratch) 0 parentSource S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 138 [] dim
        (.lit D) (.lit R) (.lit M) (parameters bits base N cst ctrl flag control scratch)
        parentTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((called dim D R M).lo (parameters bits base N cst ctrl flag control scratch))
            ((called dim D R M).hi (parameters bits base N cst ctrl flag control scratch)))
          actual S J 0 := by
  have h := CitedCompilerCorrectness.correct compiled
    (ShorLocalCallees.hadamardGenerated dim D R M).library
    ((called dim D R M).checked (parameters bits base N cst ctrl flag control scratch)
      (conditions dim D R M bits base N cst ctrl flag control scratch
        hdata hx hc hs hxc hcs hctrl hcontrol hscratch hanc hrec hfit))
  simpa only [error_zero] using h.2

def caller : GadgetDef :=
  (shGadgetsCtl.find "!ctl!cAddModN").get (by qppm_kernel_rfl)

def targetCaller : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!cAddModN")).get
    (by qppm_kernel_rfl)

theorem caller_first_source :
    (match caller.body with
      | .ite (.isZero (.var "cst")) .skip (.seq first _) => some first
      | _ => none) = some parentSource := by
  qppm_kernel_rfl

theorem caller_first_target :
    (match targetCaller.body with
      | .ite (.isZero (.var "cst")) .nop (.app (.app first _) _) => some first
      | _ => none) = some parentTarget := by
  qppm_kernel_rfl

#verify_clean draft
#verify_clean body_pin
#verify_clean called
#verify_clean draft_conditions
#verify_clean conditions
#verify_clean error_zero
#verify_clean compiled
#verify_clean compiler_correct
#verify_clean caller_first_source
#verify_clean caller_first_target

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAdd



