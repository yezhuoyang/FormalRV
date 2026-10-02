import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareSuffixAdmission

/-! Complete retained controlled comparison at multiplication's actual fourth-child entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

def source : Circ := .seq prepSource
  (.seq ShorMultiplicationAdder.majoritySource (.seq copySource (.seq inverseSource prepSource)))

def target : QParamPPMAST := .app prepTarget
  (.app ShorMultiplicationAdder.majorityTarget (.app (.app copyTarget inverseTarget) prepTarget))

attribute [local irreducible] prepFirst majority copyFlag inverse prepLast

noncomputable def draft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 24 135
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      source target :=
  CitedPacketDraft.seq (prepFirst dim D R M cmap)
    (CitedPacketDraft.seq (CitedPacketDraft.ofDraft (majority dim D R M cmap))
      (CitedPacketDraft.seqRightLeft (CitedPacketDraft.ofDraft (copyFlag dim D R M cmap))
        (CitedPacketDraft.ofDraft (inverse dim D R M cmap)) (prepLast dim D R M cmap)))

def parentArgs : List GExpr :=
  [.var "bits", .lit 2, ShorMultiplicationMasked.operands.value,
    ShorMultiplicationMasked.operands.mask, .lit 1, .var "__cw", .var "__anc"]

def parentSource : Circ := .call "!ctl!ctrlCompare" parentArgs MapExpr.idM
def parentTarget : QParamPPMAST := .call "!ctl!ctrlCompare" parentArgs MapExpr.idM

noncomputable def called (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 25 136
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      parentSource parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModCtrlCompare.gadget)
    (pg := ShorModCtrlCompare.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (draft dim D R M cmap)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem actual_call_pin :
    ShorModCtrlCompare.parentSource.substE
      (ShorModAdd.caller.params.zip ShorMultiplication.addArgs) = parentSource := by
  qppm_kernel_rfl

theorem draft_conditions (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (draft dim D R M cmap).conditions env =
      ((prepFirst dim D R M cmap).conditions env ∧
        ((majority dim D R M cmap).conditions env ∧
          ((copyFlag dim D R M cmap).conditions env ∧
            (inverse dim D R M cmap).conditions env ∧ (prepLast dim D R M cmap).conditions env ∧
            (copyFlag dim D R M cmap).hi env = (inverse dim D R M cmap).lo env ∧
            (inverse dim D R M cmap).hi env = (prepLast dim D R M cmap).lo env) ∧
          (majority dim D R M cmap).hi env = (copyFlag dim D R M cmap).lo env) ∧
        (prepFirst dim D R M cmap).hi env = (majority dim D R M cmap).lo env) := by
  qppm_kernel_rfl

theorem conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch)
    (hcs : control ≠ scratch) (hfc : control ≠ 1)
    (hanc : D + site + 956 * bits + 42 ≤ R)
    (hrec : R + record + 2868 * bits + 126 ≤ M) (hfit : M < dim) :
    (called dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  have hp := prefix_conditions dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hcontrol (by omega) (by omega) hfit
  have hm := majority_conditions dim D R M bits N a control scratch w offset site record cmap
    (by omega) hc hs (by omega) hscratch hcs (by omega) (by omega) hfit
  have hc' := copy_conditions dim D R M bits N a control scratch w offset site record cmap
    (by omega) hc (by omega) hfc (by omega) (by omega) hfit
  have hi := inverse_conditions dim D R M bits N a control scratch w offset site record cmap
    (by omega) hc hs (by omega) hscratch hcs (by omega) (by omega) hfit
  have ht := suffix_conditions dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hcontrol hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  rw [draft_conditions]
  refine ⟨hp, ⟨hm, ⟨hc', hi, ht, ?_, ?_⟩, ?_⟩, ?_⟩
  all_goals clear hp hm hc' hi ht
  all_goals qppm_prepare_closed [context, parameters]
  all_goals omega

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    ((called dim D R M cmap).bounds env).error = 0 :=
  (called dim D R M cmap).error_zero (by qppm_kernel_rfl) env

#verify_clean draft
#verify_clean called
#verify_clean actual_call_pin
#verify_clean draft_conditions
#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
