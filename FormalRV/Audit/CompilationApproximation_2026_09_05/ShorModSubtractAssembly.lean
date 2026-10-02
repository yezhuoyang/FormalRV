import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractSuffix

/-! Retained subtraction packet at the actual modular-adder third-child entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def parentArgs : List GExpr :=
  [.var "bits", .var "base", .var "N", .var "flag", .var "__cw", .var "__anc"]

def source : Circ := .seq prepSource
  (.seq adderSource prepSource)

def target : QParamPPMAST := .app prepTarget
  (.app adderTarget prepTarget)

attribute [local irreducible] prepFirst middle prepLast

noncomputable def draft (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 24 134
      (ShorModCompare.called dim D R M).after (ShorModCompare.called dim D R M).records
      (.lit 0) source target :=
  CitedCallDraft.seq (prepFirst dim D R M)
    (CitedCallDraft.seq (middle dim D R M) (prepLast dim D R M))

def additionSource : Circ := .call "!ctl!condAdd" prepArgs MapExpr.idM

def additionTarget : QParamPPMAST := .call "!ctl!condAdd" prepArgs MapExpr.idM

noncomputable def addition (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 25 135
      (ShorModCompare.called dim D R M).after (ShorModCompare.called dim D R M).records
      (.lit 0) additionSource additionTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorCondAdd.gadget)
    (pg := ShorCondAdd.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (CitedPacketDraft.ofDraft (draft dim D R M))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!condSub").get (by qppm_kernel_rfl)

theorem body_pin : additionSource = ScopedCallBoundary.sourceBody gadget parentArgs := by
  qppm_kernel_rfl

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!condSub")).get
    (by qppm_kernel_rfl)

def parentSource : Circ := .call "!ctl!condSub" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!condSub" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 26 136
      (ShorModCompare.called dim D R M).after (ShorModCompare.called dim D R M).records
      (.lit 0) parentSource parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (addition dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) body_pin (by qppm_kernel_rfl)

theorem draft_conditions (dim D R M : Nat) (env : VarEnv) :
    (draft dim D R M).conditions env =
      ((prepFirst dim D R M).conditions env ∧
        ((middle dim D R M).conditions env ∧ (prepLast dim D R M).conditions env ∧
          (middle dim D R M).hi env = (prepLast dim D R M).lo env) ∧
        (prepFirst dim D R M).hi env = (middle dim D R M).lo env) := by
  qppm_kernel_rfl


theorem conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : flag < D) (hc : control < D) (hs : scratch < D)
    (hxc : flag ≠ control) (hcs : control ≠ scratch)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 708 * bits + 21 ≤ R) (hrec : R + 2124 * bits + 63 ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  have hpAnc : D + 481 * bits + 21 ≤ R := by omega
  have hpRec : R + 1443 * bits + 63 ≤ M := by omega
  have hmAnc : D + 687 * bits + 21 ≤ R := by omega
  have hmRec : R + 2061 * bits + 63 ≤ M := by omega
  have hfirst := prefix_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hc hxc hflag hcontrol hpAnc hpRec hfit
  have hmiddle := middle_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hc hs hcs hcontrol hscratch hmAnc hmRec hfit
  have hlast := suffix_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hc hxc hflag hcontrol hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  change (draft dim D R M).conditions
    (parameters bits base N cst ctrl flag control scratch)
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

theorem produced (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : flag < D) (hc : control < D) (hs : scratch < D)
    (hxc : flag ≠ control) (hcs : control ≠ scratch)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 708 * bits + 21 ≤ R) (hrec : R + 2124 * bits + 63 ≤ M) (hfit : M < dim) :
    ∃ P S : FormalRV.Framework.BaseCom dim,
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        CitedCallPacket.Packet shGadgetsCtl ShorCompileStages.resolvedGs 26 136
          ((context dim D R M).cfgAt (.lit 0))
          (ShorModCompare.called dim D R M).after (called dim D R M).after
          (ShorModCompare.called dim D R M).records (called dim D R M).records [] dim
          (parameters bits base N cst ctrl flag control scratch) 0 D M
          ((called dim D R M).lo (parameters bits base N cst ctrl flag control scratch))
          ((called dim D R M).hi (parameters bits base N cst ctrl flag control scratch))
          parentSource parentTarget P S J
          ((called dim D R M).bounds (parameters bits base N cst ctrl flag control scratch)) :=
  (called dim D R M).produced (parameters bits base N cst ctrl flag control scratch)
    (conditions dim D R M bits base N cst ctrl flag control scratch
      hdata hx hc hs hxc hcs hflag hcontrol hscratch hanc hrec hfit)

theorem previous_boundary (dim D R M bits base N cst ctrl flag control scratch : Nat) :
    (ShorModCompare.called dim D R M).hi (parameters bits base N cst ctrl flag control scratch) =
      (called dim D R M).lo (parameters bits base N cst ctrl flag control scratch) := by
  qppm_prepare_closed [context, parameters]

theorem caller_third_source :
    (match ShorModAdd.caller.body with
      | .ite (.isZero (.var "cst")) .skip (.seq _ (.seq _ (.seq third _))) => some third
      | _ => none) = some parentSource := by
  qppm_kernel_rfl

theorem caller_third_target :
    (match ShorModAdd.targetCaller.body with
      | .ite (.isZero (.var "cst")) .nop
          (.app (.app _ (.app _ (.app third _))) _) => some third
      | _ => none) = some parentTarget := by
  qppm_kernel_rfl

#verify_clean draft
#verify_clean addition
#verify_clean body_pin
#verify_clean called
#verify_clean draft_conditions
#verify_clean conditions
#verify_clean error_zero
#verify_clean compiled
#verify_clean produced
#verify_clean previous_boundary
#verify_clean caller_third_source
#verify_clean caller_third_target

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract
