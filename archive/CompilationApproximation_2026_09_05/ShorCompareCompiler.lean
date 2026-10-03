import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareSuffix
import FormalRV.QParamSpecPPM.CitedSequenceGrouping
import FormalRV.QParamSpecPPM.CitedPacketCompiler

/-! Compiler endpoint for the actual controlled constant-comparison parent. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def source : Circ := .seq prepSource
  (.seq ShorCondAdd.majoritySource (.seq copySource (.seq inverseSource prepSource)))

def target : QParamPPMAST := .app prepTarget
  (.app ShorCondAdd.majorityTarget (.app (.app copyTarget inverseTarget) prepTarget))

attribute [local irreducible] prepFirst majority copyFlag inverse prepLast

noncomputable def draft (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 22 132
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  CitedPacketDraft.seq (CitedPacketDraft.ofDraft (prepFirst dim D R M))
    (CitedPacketDraft.seq (CitedPacketDraft.ofDraft (majority dim D R M))
      (CitedPacketDraft.seqRightLeft (CitedPacketDraft.ofDraft (copyFlag dim D R M))
        (CitedPacketDraft.ofDraft (inverse dim D R M))
        (CitedPacketDraft.ofDraft (prepLast dim D R M))))

def gadget : GadgetDef := (shGadgetsCtl.find "!ctl!compareConst").get (by qppm_kernel_rfl)

theorem body_pin : gadget.body = source := by qppm_kernel_rfl

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == "!ctl!compareConst")).get
    (by qppm_kernel_rfl)

def parentArgs : List GExpr :=
  [.var "bits", .var "base", .var "N", .var "flag", .var "__cw", .var "__anc"]
def parentSource : Circ := .call "!ctl!compareConst" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!compareConst" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 23 133
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) parentSource parentTarget :=
  CitedPacketDraft.callWithBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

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

theorem conditions (dim D R M bits base N flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D) (hs : scratch < D)
    (hfc : flag ≠ control) (hcs : control ≠ scratch)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hscratch : scratch < base ∨ base + 2 * bits < scratch)
    (hanc : D + 212 * bits + 21 ≤ R) (hrec : R + 636 * bits + 63 ≤ M) (hfit : M < dim) :
    (called dim D R M).conditions (parameters bits base N flag control scratch) := by
  have hpAnc : D + 3 * bits ≤ R := by omega
  have hpRec : R + 9 * bits ≤ M := by omega
  have hmAnc : D + 106 * bits ≤ R := by omega
  have hmRec : R + 318 * bits ≤ M := by omega
  have hcAnc : D + 106 * bits + 21 ≤ R := by omega
  have hcRec : R + 318 * bits + 63 ≤ M := by omega
  have hiAnc : D + 209 * bits + 21 ≤ R := by omega
  have hiRec : R + 627 * bits + 63 ≤ M := by omega
  have hfirst := prefix_conditions dim D R M bits base N flag control scratch
    hdata hf hc hfc hflag hcontrol hpAnc hpRec hfit
  have hmajor := majority_conditions dim D R M bits base N flag control scratch
    hdata hc hs hcs hcontrol hscratch hmAnc hmRec hfit
  have hcopy := copy_conditions dim D R M bits base N flag control scratch
    hdata hf hc hfc hflag hcontrol hcAnc hcRec hfit
  have hinverse := inverse_conditions dim D R M bits base N flag control scratch
    hdata hc hs hcs hcontrol hscratch hiAnc hiRec hfit
  have hlast := suffix_conditions dim D R M bits base N flag control scratch
    hdata hf hc hfc hflag hcontrol hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  rw [draft_conditions]
  refine ⟨hfirst, ⟨hmajor, ⟨hcopy, hinverse, hlast, ?_, ?_⟩, ?_⟩, ?_⟩
  all_goals clear hfirst hmajor hcopy hinverse hlast
  all_goals qppm_prepare_closed [context, parameters]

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
    (hanc : D + 212 * bits + 21 ≤ R) (hrec : R + 636 * bits + 63 ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 23 [] dim
        (parameters bits base N flag control scratch) 0 parentSource S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 133 [] dim
        (.lit D) (.lit R) (.lit M) (parameters bits base N flag control scratch)
        parentTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((called dim D R M).lo (parameters bits base N flag control scratch))
            ((called dim D R M).hi (parameters bits base N flag control scratch)))
          actual S J 0 := by
  have h := CitedPacketDraft.correct compiled
    (ShorLocalCallees.hadamardGenerated dim D R M).library
    ((called dim D R M).produced (parameters bits base N flag control scratch)
      (conditions dim D R M bits base N flag control scratch
        hdata hf hc hs hfc hcs hflag hcontrol hscratch hanc hrec hfit))
  simpa only [error_zero] using h.2

#verify_clean draft
#verify_clean body_pin
#verify_clean called
#verify_clean draft_conditions
#verify_clean conditions
#verify_clean error_zero
#verify_clean compiled
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompare




