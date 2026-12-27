import FormalRV.Compile.Target.SparseReplayProducer

/-!
# Sparse replay derivations for the canonical reservation convention

This module covers sparse replay for the canonical reservation convention. Unlike arbitrary semantic
replay plans, the inductive `Derivation` uses exactly the advances computed by the producer.
Acceptance is a conclusion of local matching and structural composition (`Derivation.nonempty`,
`Derivation.complete`, `Derivation.accepted`).
-/

namespace FormalRV.Compile.SparseReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine Matched)

inductive Derivation (code : CodeBlock) (decls : List (String × String × Nat)) :
    List Cursor → SourceExecution.Action → List Action → List Cursor → Prop where
  | skip (before) : Derivation code decls before .skip [] before
  | leaf (matched : List.Forall₂ (Matched code decls source target)
      (before.map (advance (gap target))) after) :
      Derivation code decls before source [.atom target] after
  | seq (first : Derivation code decls before a left middle)
      (second : Derivation code decls middle b right after) :
      Derivation code decls before (.seq a b) (left ++ right) after
  | guard {ctx : Instrument.Context} {site : CSite} {body target pair}
      (inside : Derivation code decls before body (spine target) taken)
      (selector : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
      Derivation code decls before (.guard ctx site body) [.guard [pair] target]
        (taken ++ before.map (advance (fun c ↦ ceiling target - c.reserved)))

variable {code : CodeBlock}

theorem Derivation.nonempty (d : Derivation code decls before source target after)
    (hb : before ≠ []) : after ≠ [] := by
  induction d with
  | skip => exact hb
  | leaf h =>
    intro he
    have hl := h.length_eq
    simp only [List.length_map, he, List.length_nil] at hl
    exact hb (List.length_eq_zero_iff.mp hl)
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hb)
  | guard _ _ ih =>
    intro he
    exact ih hb (List.append_eq_nil_iff.mp he).1

theorem Derivation.complete (d : Derivation code decls before source target after)
    (hb : before ≠ []) (rest : List Action) :
    summary code decls before source (target ++ rest) = some (after, target, rest) := by
  induction d generalizing rest with
  | skip => simp [summary, certify]
  | leaf h => exact certify_leaf_complete h hb rest
  | seq first second ih₁ ih₂ =>
    rw [List.append_assoc, summary_seq, ih₁ hb]
    simp only [Option.bind_some]
    rw [ih₂ (first.nonempty hb)]
    rfl
  | @guard before taken ctx site body target pair inside selector ih =>
    have hi := ih hb []
    simp only [List.append_nil] at hi
    rw [List.singleton_append, summary_guard code decls before ctx site body target pair rest
      selector, hi]
    rfl

theorem Derivation.accepted (d : Derivation code decls before source (spine target) after)
    (hb : before ≠ []) : (certifyAll code decls before source target).isSome = true := by
  have hc := d.complete hb []
  simp only [List.append_nil] at hc
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hc
  have hempty := congrArg (fun p ↦ p.2.2) he
  dsimp only at hempty
  simp [certifyAll, hr, hempty]

#verify_clean Derivation.nonempty
#verify_clean Derivation.complete
#verify_clean Derivation.accepted

end FormalRV.Compile.SparseReplay
