import FormalRV.Examples.GE2021Round.RepetitionCall
import FormalRV.Examples.GE2021Round.RepetitionParsedResources
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceCompletion

/-! Every source call returns within its declared span. The final sized decoder also
finishes within the written program bound, for every positive number of rounds. -/
namespace FormalRV.Examples.GE2021Round.RepetitionCompletion
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize Resource
open RepetitionSource (file globals args callTime callOps loopBody loop decoder decodeOp)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def gadgetFuel := LeafInput.gadget.body.nodes + 1

theorem callee (n i : Nat) : SourceCompletion.check timing (file n).gadgets (globals n)
    (RepetitionInput.fields n) gadgetFuel
    (SourceCompletion.arguments (globals n) [("i", i)] LeafInput.gadget args)
    ["surfaceRound"] (353800 * i) LeafInput.gadget.body (353800 * i + 353800) = true := by
  apply PrimitiveSourceCompletion.primitive
  · exact RepetitionCall.callee_source n i
  · exact LeafInput.plain
  · exact PrimitiveSourceCompletion.ends_of_services (RepetitionCall.services n i)
  · exact Nat.lt_succ_self _

theorem call (n i deadline : Nat) (within : 353800 * i + 353800 ≤ deadline) :
    SourceCompletion.check timing (file n).gadgets (globals n) (RepetitionInput.fields n)
      (gadgetFuel + 1) [("i", i)] [] (353800 * i) loopBody deadline = true := by
  apply CompletionAssembly.call (gadget := LeafInput.gadget) (budget := ⟨1457, 400000⟩)
  · rfl
  · exact RepetitionSource.found n
  · rfl
  · change (true && true && true && true &&
      decide (353800 * i + 353800 ≤ deadline ∧ 353800 ≤ 400000)) = true
    simp only [Bool.true_and, decide_eq_true_eq]
    exact ⟨within, by omega⟩
  · simpa only [SourceCompletion.start, SourceCompletion.span, callTime, Time.toNs,
      nexpr_eval, Nat.add_zero] using callee n i

theorem loop_check (n : Nat) : SourceCompletion.check timing (file n).gadgets (globals n)
    (RepetitionInput.fields n) (gadgetFuel + 2) [] [] 0 loop
      (RepetitionServices.finish n) = true := by
  apply CompletionAssembly.loop
  · rfl
  · change (List.range n).all _ = true
    apply List.all_eq_true.mpr
    intro i member
    have inside := List.mem_range.mp member
    simpa only [nexpr_eval, RepetitionSource.period, Time.toNs, Nat.zero_add,
      Nat.mul_comm] using call n i (RepetitionServices.finish n)
        (by unfold RepetitionServices.finish; omega)

theorem decoder_check (n : Nat) (positive : 0 < n) : SourceCompletion.check timing
    (file n).gadgets (globals n) (RepetitionInput.fields n) (gadgetFuel + 2) [] [] 0
      (.op decoder) (RepetitionServices.finish n) = true := by
  obtain ⟨saved, same, _, accepted⟩ := RepetitionParsedResources.certified n positive
  have ends := (AuthoredResourceSpec.Budget.sound _ saved accepted).2
  have member : decodeOp n ∈ saved.ops := by
    rw [same]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have last := ends _ (List.mem_map.mpr ⟨decodeOp n, member, rfl⟩)
  simp only [SourceCompletion.check]
  exact Bool.and_eq_true_iff.mpr ⟨by rfl, decide_eq_true last⟩

def certificate (n : Nat) (positive : 0 < n) : SourceCompletion.Certificate timing
    (RepetitionInput.fields n) (file n) (RepetitionServices.finish n) where
  fuel := gadgetFuel + 3
  accepted := by
    rw [RepetitionSource.file_shape]
    exact CompletionAssembly.sequence _ _ _ _ _ _ _ _ _ _ _
      (loop_check n) (decoder_check n positive)

#verify_clean callee
#verify_clean call
#verify_clean loop_check
#verify_clean decoder_check
#verify_clean certificate
end FormalRV.Examples.GE2021Round.RepetitionCompletion
