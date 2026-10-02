import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareSuffix
import FormalRV.QParamSpecPPM.CitedSequenceGrouping
import FormalRV.QParamSpecPPM.CitedPacketCompiler
import FormalRV.QParamSpecPPM.CitedPacketEntry

/-! Retained masked-comparison packet at the actual modular-adder fourth-child entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def source : Circ := .seq prepSource
  (.seq ShorCondAdd.majoritySource (.seq copySource (.seq inverseSource prepSource)))

def target : QParamPPMAST := .app prepTarget
  (.app ShorCondAdd.majorityTarget (.app (.app copyTarget inverseTarget) prepTarget))

attribute [local irreducible] prepFirst majority copyFlag inverse prepLast

noncomputable def draft (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 24 135
      (ShorModSubtract.called dim D R M).after
      (ShorModSubtract.called dim D R M).records (.lit 0) source target :=
  CitedPacketDraft.seq (CitedPacketDraft.ofDraft (prepFirst dim D R M))
    (CitedPacketDraft.seq (CitedPacketDraft.ofDraft (majority dim D R M))
      (CitedPacketDraft.seqRightLeft (CitedPacketDraft.ofDraft (copyFlag dim D R M))
        (CitedPacketDraft.ofDraft (inverse dim D R M))
        (CitedPacketDraft.ofDraft (prepLast dim D R M))))

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!ctrlCompare").get (by qppm_kernel_rfl)

theorem body_pin : gadget.body = source := by qppm_kernel_rfl

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!ctrlCompare")).get
    (by qppm_kernel_rfl)

def parentArgs : List GExpr :=
  [.var "bits", .var "base", .var "cst", .var "ctrl", .var "flag", .var "__cw", .var "__anc"]
def parentSource : Circ := .call "!ctl!ctrlCompare" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!ctrlCompare" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 25 136
      (ShorModSubtract.called dim D R M).after
      (ShorModSubtract.called dim D R M).records (.lit 0) parentSource parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem draft_conditions (dim D R M : Nat) (env : VarEnv) :
    (draft dim D R M).conditions env =
      ((prepFirst dim D R M).conditions env ∧
        ((majority dim D R M).conditions env ∧
          ((copyFlag dim D R M).conditions env ∧
            (inverse dim D R M).conditions env ∧ (prepLast dim D R M).conditions env ∧
            (copyFlag dim D R M).hi env = (inverse dim D R M).lo env ∧
            (inverse dim D R M).hi env = (prepLast dim D R M).lo env) ∧
          (majority dim D R M).hi env = (copyFlag dim D R M).lo env) ∧
        (prepFirst dim D R M).hi env = (majority dim D R M).lo env) := by
  qppm_kernel_rfl

theorem prep_majority_boundary (dim D R M bits base N cst ctrl flag control scratch : Nat) :
    (prepFirst dim D R M).hi (parameters bits base N cst ctrl flag control scratch) =
      (majority dim D R M).lo (parameters bits base N cst ctrl flag control scratch) := by
  qppm_prepare_closed [context, parameters]

theorem majority_copy_boundary (dim D R M bits base N cst ctrl flag control scratch : Nat) :
    (majority dim D R M).hi (parameters bits base N cst ctrl flag control scratch) =
      (copyFlag dim D R M).lo (parameters bits base N cst ctrl flag control scratch) := by
  qppm_prepare_closed [context, parameters]

theorem copy_inverse_boundary (dim D R M bits base N cst ctrl flag control scratch : Nat) :
    (copyFlag dim D R M).hi (parameters bits base N cst ctrl flag control scratch) =
      (inverse dim D R M).lo (parameters bits base N cst ctrl flag control scratch) := by
  qppm_prepare_closed [context, parameters]

theorem inverse_prep_boundary (dim D R M bits base N cst ctrl flag control scratch : Nat) :
    (inverse dim D R M).hi (parameters bits base N cst ctrl flag control scratch) =
      (prepLast dim D R M).lo (parameters bits base N cst ctrl flag control scratch) := by
  qppm_prepare_closed [context, parameters]

theorem call_conditions (dim D R M : Nat) (env : VarEnv)
    (h : (draft dim D R M).conditions env) : (called dim D R M).conditions env := by
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, h⟩

theorem conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hx : ctrl < D) (hxc : ctrl ≠ control)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 956 * bits + 42 ≤ R) (hrec : R + 2868 * bits + 126 ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  have hpAnc : D + 729 * bits + 21 ≤ R := by omega
  have hpRec : R + 2187 * bits + 63 ≤ M := by omega
  have hmAnc : D + 832 * bits + 21 ≤ R := by omega
  have hmRec : R + 2496 * bits + 63 ≤ M := by omega
  have hcAnc : D + 832 * bits + 42 ≤ R := by omega
  have hcRec : R + 2496 * bits + 126 ≤ M := by omega
  have hiAnc : D + 935 * bits + 42 ≤ R := by omega
  have hiRec : R + 2805 * bits + 126 ≤ M := by omega
  have hfirst := prefix_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hc hxc hctrl hcontrol hpAnc hpRec hfit
  have hmajor := majority_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hc hs hcs hcontrol hscratch hmAnc hmRec hfit
  have hcopy := copy_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hf hc hfc hflag hcontrol hcAnc hcRec hfit
  have hinverse := inverse_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hc hs hcs hcontrol hscratch hiAnc hiRec hfit
  have hlast := suffix_conditions dim D R M bits base N cst ctrl flag control scratch
    hdata hx hc hxc hctrl hcontrol hanc hrec hfit
  apply call_conditions
  rw [draft_conditions]
  exact ⟨hfirst, ⟨hmajor, ⟨hcopy, hinverse, hlast,
    copy_inverse_boundary dim D R M bits base N cst ctrl flag control scratch,
    inverse_prep_boundary dim D R M bits base N cst ctrl flag control scratch⟩,
    majority_copy_boundary dim D R M bits base N cst ctrl flag control scratch⟩,
    prep_majority_boundary dim D R M bits base N cst ctrl flag control scratch⟩

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((called dim D R M).bounds env).error = 0 :=
  (called dim D R M).error_zero (by qppm_kernel_rfl) env

def compiled : CitedCompile.At Synthesis.truncate parentSource :=
  (CitedCompile.compile Synthesis.truncate parentSource).get (by qppm_kernel_rfl)

theorem produced (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hx : ctrl < D) (hxc : ctrl ≠ control)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 956 * bits + 42 ≤ R) (hrec : R + 2868 * bits + 126 ≤ M) (hfit : M < dim) :
    ∃ P S : FormalRV.Framework.BaseCom dim,
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        CitedCallPacket.Packet shGadgetsCtl ShorCompileStages.resolvedGs 25 136
          ((context dim D R M).cfgAt (.lit 0))
          (ShorModSubtract.called dim D R M).after (called dim D R M).after
          (ShorModSubtract.called dim D R M).records (called dim D R M).records [] dim
          (parameters bits base N cst ctrl flag control scratch) 0 D M
          ((called dim D R M).lo (parameters bits base N cst ctrl flag control scratch))
          ((called dim D R M).hi (parameters bits base N cst ctrl flag control scratch))
          parentSource parentTarget P S J
          ((called dim D R M).bounds (parameters bits base N cst ctrl flag control scratch)) :=
  (called dim D R M).produced (parameters bits base N cst ctrl flag control scratch)
    (conditions dim D R M bits base N cst ctrl flag control scratch
      hdata hf hc hs hx hxc hctrl hfc hcs hflag hcontrol hscratch hanc hrec hfit)

theorem previous_boundary (dim D R M bits base N cst ctrl flag control scratch : Nat) :
    (ShorModSubtract.called dim D R M).hi (parameters bits base N cst ctrl flag control scratch) =
      (called dim D R M).lo (parameters bits base N cst ctrl flag control scratch) := by
  qppm_prepare_closed [context, parameters]

theorem caller_fourth_source :
    (match ShorModAdd.caller.body with
      | .ite (.isZero (.var "cst")) .skip (.seq _ (.seq _ (.seq _ (.seq fourth _)))) =>
          some fourth
      | _ => none) = some parentSource := by
  qppm_kernel_rfl

theorem caller_fourth_target :
    (match ShorModAdd.targetCaller.body with
      | .ite (.isZero (.var "cst")) .nop (.app (.app _ (.app _ (.app _ fourth))) _) =>
          some fourth
      | _ => none) = some parentTarget := by
  qppm_kernel_rfl

#verify_clean draft
#verify_clean body_pin
#verify_clean called
#verify_clean draft_conditions
#verify_clean prep_majority_boundary
#verify_clean majority_copy_boundary
#verify_clean copy_inverse_boundary
#verify_clean inverse_prep_boundary
#verify_clean call_conditions
#verify_clean conditions
#verify_clean error_zero
#verify_clean compiled
#verify_clean produced
#verify_clean previous_boundary
#verify_clean caller_fourth_source
#verify_clean caller_fourth_target

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare
