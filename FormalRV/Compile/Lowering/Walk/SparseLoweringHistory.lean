import FormalRV.Compile.Lowering.Walk.LoweringHistory
import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalSparse

/-!
# Relative histories under canonical sparse replay

Relative histories survive canonical sparse replay, and reservation padding never becomes a write
(`history_unreserve`, `histories_refine`). `sparse_history` constructs exact new-write histories and return
invariants for the canonical sparse producer: the receipt and the sparse cursor correspondence are constructed
from accepted lowering, and neither a supplied replay plan nor a supplied callee history is needed.
-/

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open LocalLowering (Config State)
open GuardedPreparationCursor (Cursor)

theorem history_unreserve (history : ContextHistory.Delta env before after
    (staticCursor env before input) shadow) (related : SparseReplay.Below output shadow) :
    ContextHistory.Delta env before after input output := by
  rw [related.2]
  obtain ⟨writes, h⟩ := history
  exact ⟨writes, ⟨h.valid, h.ports, h.records, h.family, h.addressing, h.ledger⟩⟩

theorem histories_refine (related : List.Forall₂ SparseReplay.Below actual shadow)
    (histories : ContextHistory.Branches env before after
      (inputs.map (staticCursor env before)) shadow) :
    ContextHistory.Branches env before after inputs actual := by
  induction related with
  | nil => simp [ContextHistory.Branches]
  | @cons a b actual shadow relation relations ih =>
      intro output member
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨original, originalMember, history⟩ := histories b (by simp)
        obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp originalMember
        exact ⟨input, inputMember, history_unreserve history relation⟩
      · exact ih (fun c hc ↦ histories c (by simp [hc])) output member

/-- Construct exact new-write histories and return invariants for the canonical sparse producer. -/
theorem sparse_history (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.summary.Conditions cfg env decls)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx program)
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.after c) ∧
      ContextHistory.Branches env state result.after before after := by
  let shadow := before.map (staticCursor env state)
  have shadowValid : ∀ c ∈ shadow, LocalLowering.Invariant cfg env ctx state c := by
    intro c hc
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp hc
    exact (valid original originalMember).exact
  let receipt := lower_history cfg env ctx decls gadgets fuel state program shadow result
    positive rounds accepted conditions shadowValid
  have related : List.Forall₂ SparseReplay.Below before shadow := by
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro c hc
    exact ⟨(valid c hc).bound, rfl⟩
  have occupied : shadow ≠ [] := by
    cases before with
    | nil => exact False.elim (nonempty rfl)
    | cons cursor rest => exact List.cons_ne_nil _ _
  have reserved : ∀ c ∈ shadow, c.reserved = env.eval state.bindings.next := by
    intro c hc
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp hc
    rfl
  obtain ⟨after, replay, relations⟩ := SparseReplay.refine_dense receipt.sourceProof.plan.derivation
    occupied (env.eval state.bindings.next) reserved related
  exact ⟨after, replay, sparse_invariants relations receipt.invariant,
    histories_refine relations receipt.histories⟩

#verify_clean history_unreserve
#verify_clean histories_refine
#verify_clean sparse_history

end FormalRV.Compile.HierarchicalLowering
