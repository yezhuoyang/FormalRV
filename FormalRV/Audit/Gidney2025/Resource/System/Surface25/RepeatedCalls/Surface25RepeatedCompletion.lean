import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedReservations
import FormalRV.QParamSpecSys.PrimitiveSourceCompletion

/-! Canonical source completion for the repeated extraction/decoder program. A primitive
callee's saved source and service window prove its completion once for arbitrary indices;
the caller adds its named return and explicit decoder before composing the source loop. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCompletion
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys Materialize
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (file localOps args callTime decoder loopBody)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def gadgetFuel := Surface25LocalSource.gadget.body.nodes + 1

theorem callee (i : Nat) : SourceCompletion.check timing file.gadgets file.witness
    Surface25ParsedSpec.fields gadgetFuel
    (SourceCompletion.arguments file.witness [("i", i)] Surface25LocalSource.gadget args)
    ["surfaceRound"] (212175 * i) Surface25LocalSource.gadget.body
    (212175 * i + 202175) = true := by
  apply PrimitiveSourceCompletion.primitive (ops := localOps i)
  · have source := Surface25PrimitiveTemplate.source 0 (624 * i) (624 * i) (212175 * i)
      ["surfaceRound"]
    rw [Surface25RepeatedSource.same_gadgets, Surface25RepeatedSource.same_globals]
    simpa only [SourceCompletion.arguments, args, nexpr_eval, envOf,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.find?_cons,
      List.find?_nil, Bool.true_eq, if_true, Option.map_some, Option.getD_some] using source
  · exact Surface25SourceCall.primitive_body
  · exact PrimitiveSourceCompletion.ends_of_services (Surface25RepeatedCall.services i)
  · exact Nat.lt_succ_self _

theorem call (i deadline : Nat) (within : 212175 * i + 202175 ≤ deadline) :
    SourceCompletion.check timing file.gadgets file.witness Surface25ParsedSpec.fields
      (gadgetFuel + 1) [("i", i)] [] (212175 * i) (.call "surfaceRound" args callTime)
      deadline = true := by
  apply CompletionAssembly.call (gadget := Surface25LocalSource.gadget)
    (budget := Surface25StorageFacts.budget)
  · rfl
  · rw [Surface25RepeatedSource.same_gadgets]
    exact Surface25LocalSource.found
  · rfl
  · change (true && true && true && true &&
      decide (212175 * i + 202175 ≤ deadline ∧ 202175 ≤ 202175)) = true
    simp only [Bool.true_and, decide_eq_true_eq]
    exact ⟨within, Nat.le_refl _⟩
  · simpa only [SourceCompletion.start, SourceCompletion.span, callTime, Time.toNs,
      nexpr_eval, Nat.add_zero] using callee i

theorem iteration (n i : Nat) (inside : i < n) : SourceCompletion.check timing file.gadgets
    file.witness Surface25ParsedSpec.fields (gadgetFuel + 2) [("i", i)] []
    (212175 * i) loopBody (212175 * n) = true := by
  rw [Surface25RepeatedSource.body_shape]
  apply CompletionAssembly.sequence
  · exact call i (212175 * n) (by omega)
  · simp only [SourceCompletion.check]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by rfl, ?_⟩
    change decide (212175 * i + 202175 + 10000 ≤ 212175 * n) = true
    apply decide_eq_true
    omega

theorem program_check (n : Nat) : SourceCompletion.check timing file.gadgets file.witness
    Surface25ParsedSpec.fields (gadgetFuel + 3) [] [] 0
    (Surface25RepeatedSource.program n) (212175 * n) = true := by
  apply CompletionAssembly.loop
  · rfl
  · apply List.all_eq_true.mpr
    intro i member
    have inside : i < n := by simpa using List.mem_range.mp member
    simpa only [nexpr_eval, Surface25RepeatedSource.period, Time.toNs, Nat.zero_add,
      Nat.mul_comm] using iteration n i inside

def certificate : SourceCompletion.Certificate timing Surface25ParsedSpec.fields file 4455675 where
  fuel := gadgetFuel + 3
  accepted := by rw [Surface25RepeatedSource.file_shape]; exact program_check 21

theorem all_returns {finish : Nat}
    (event : SourceCompletion.Event timing file.gadgets file.witness [] 0 file.body finish) :
    finish ≤ 4455675 := certificate.all_events_finish event

#verify_clean callee
#verify_clean call
#verify_clean iteration
#verify_clean program_check
#verify_clean certificate
#verify_clean all_returns
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCompletion
