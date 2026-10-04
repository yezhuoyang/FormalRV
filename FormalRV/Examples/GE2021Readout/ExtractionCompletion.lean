import FormalRV.Examples.GE2021Readout.ExtractionContract
import FormalRV.QParamSpecSys.SourceAssembly.LocalCallCompletion

/-! The extraction return coincides with its final release. This local fact lets callers
reuse physical timing bounds without reopening the extraction body or enumerating loops. -/
namespace FormalRV.Examples.GE2021Readout.ExtractionCompletion
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open GE2021Round SourceCompletion
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def lastTemplate : SysOp := LeafTemplate.templates[6083]'(by decide +kernel)

theorem last_member : lastTemplate ∈ LeafTemplate.templates := List.getElem_mem _

theorem last_shape : lastTemplate.startAt = ⟨.lit 353800, .ns⟩ ∧
    lastTemplate.kind = .releaseAncilla (.lit 1) := by decide +kernel

theorem return_present (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    ∃ op ∈ ExtractionContract.ops globals data ancilla syndrome epoch,
      op.startAt.toNs (envOf globals) + opHoldNsAt Input.timing (envOf globals) op.kind =
        epoch + 353800 := by
  refine ⟨instantiateOp (LeafTemplate.bindings data ancilla syndrome ++ globals) epoch
    lastTemplate, List.mem_map.mpr ⟨lastTemplate, last_member, rfl⟩, ?_⟩
  simp only [instantiateOp, substOp, last_shape.1, last_shape.2, substIdx,
    Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs, Nat.add_zero]

def depth := Input.extraction.body.nodes + 1

theorem call (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time) (deadline fuel : Nat)
    (fresh : active.contains "surfaceRound" = false)
    (scope : ([data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (finish : start globals locals offset time + 353800 ≤ deadline)
    (enough : depth < fuel) :
    check Input.timing Input.program.gadgets globals (ExtractionContract.fields globals)
      fuel locals active offset (.call "surfaceRound" [data, ancilla, syndrome] time)
        deadline = true := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      apply CompletionAssembly.call (gadget := Input.extraction)
        (budget := ExtractionContract.budget)
      · exact fresh
      · rfl
      · exact ExtractionContract.named globals
      · change (true && [data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
          exprClosed (locals ++ globals) time.value && true &&
          decide (start globals locals offset time + 353800 ≤ deadline ∧
            353800 ≤ 2132000)) = true
        simp only [Bool.true_and, scope, Bool.and_self, Bool.true_and]
        exact decide_eq_true ⟨finish, by decide⟩
      · exact PrimitiveSourceCompletion.primitive _
          (ExtractionContract.source globals (data.eval (envOf (locals ++ globals)))
            (ancilla.eval (envOf (locals ++ globals)))
            (syndrome.eval (envOf (locals ++ globals))) (start globals locals offset time)
            ("surfaceRound" :: active)) LeafInput.plain
          (PrimitiveSourceCompletion.ends_of_services
            (ExtractionContract.services globals (data.eval (envOf (locals ++ globals)))
              (ancilla.eval (envOf (locals ++ globals)))
              (syndrome.eval (envOf (locals ++ globals))) (start globals locals offset time)))
          fuel (by unfold depth at enough; omega)

/-- The caller supplies only its source expansion and deadline; the leaf closes itself. -/
theorem family (globals : Bindings) : LocalCallCompletion.Family Input.timing
    Input.program.gadgets globals (ExtractionContract.fields globals)
    (fun name ↦ name == "surfaceRound") depth := by
  intro locals active offset name args time ops allowed source deadline ends fuel enough
  have same : name = "surfaceRound" := of_decide_eq_true allowed
  subst name
  cases source with
  | call fresh found header body =>
      rename_i gadget
      have same : gadget = Input.extraction := by
        have saved : Input.program.gadgets.find? (fun g ↦ g.name == "surfaceRound") =
            some Input.extraction := by rfl
        exact Option.some.inj (found.symm.trans saved)
      subst gadget
      have shape : args.length = 3 := by
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp header).1).1
      rcases args with _ | ⟨data, _ | ⟨ancilla, _ | ⟨syndrome, rest⟩⟩⟩
      all_goals try simp at shape
      have tail : rest = [] := by simpa using shape
      subst rest
      have sameOps := body.unique (ExtractionContract.source globals
        (data.eval (envOf (locals ++ globals))) (ancilla.eval (envOf (locals ++ globals)))
        (syndrome.eval (envOf (locals ++ globals))) (start globals locals offset time)
        ("surfaceRound" :: active))
      rw [sameOps] at ends
      obtain ⟨last, member, endAt⟩ := return_present globals
        (data.eval (envOf (locals ++ globals))) (ancilla.eval (envOf (locals ++ globals)))
        (syndrome.eval (envOf (locals ++ globals))) (start globals locals offset time)
      apply call globals locals active offset data ancilla syndrome time deadline fuel fresh
      · simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
          Bool.true_and] using header
      · rw [← endAt]
        exact ends last member
      · exact enough

#verify_clean last_member
#verify_clean last_shape
#verify_clean return_present
#verify_clean call
#verify_clean family
end FormalRV.Examples.GE2021Readout.ExtractionCompletion
