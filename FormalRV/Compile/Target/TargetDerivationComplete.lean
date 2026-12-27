import FormalRV.Compile.Target.TargetDerivationProducer

/-!
# Completeness of the target derivation producer

This module proves that the independent target producer accepts every existing compositional derivation
at its stated budgets (`accepted`, with `iterations_accepted`) and returns the same decoded tree
(`tree_eq`). Finite loop instances and callees are reconstructed by the producer itself.
-/

namespace FormalRV.Compile.TargetDerivationComplete

open FormalRV.QParamQEC.Syntax
open TargetComposition (Derivation)
open TargetDerivationProducer

private theorem bind_some (x : Option α) (f : α → Option β)
    (hx : x.isSome = true) (hf : ∀ a, (f a).isSome = true) : (x.bind f).isSome = true := by
  cases x with
  | none => contradiction
  | some a => exact hf a

theorem iterations_accepted
    (step : ∀ ctx input, Option (Certificate gadgets budget fuel ctx input))
    (contexts : Nat → TargetExecution.Context) (input : List Prog) (start count : Nat)
    (accepted : ∀ i < count, (step (contexts (start + i)) input).isSome = true) :
    (iterations step contexts input start count).isSome = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp only [iterations]
      apply bind_some _ _ (by simpa using! accepted 0 (by omega))
      intro head
      apply bind_some _ _ (ih (start + 1) (by
        intro i hi
        have shifted := accepted (i + 1) (by omega)
        rw [show start + 1 + i = start + (i + 1) by omega]
        exact shifted))
      intro tail
      rfl

theorem accepted (d : Derivation gadgets budget fuel ctx input tree) :
    (certify gadgets budget fuel ctx input).isSome = true := by
  induction d with
  | nil => rfl
  | protocol p continuation ih =>
      rw [certify]
      · split
        · rename_i q rest found
          have eq := (TranslationValidation.readPrefix_instructions p _).symm.trans found
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
          exact bind_some _ _ ih (fun _ ↦ rfl)
        · rename_i absent
          rw [TranslationValidation.readPrefix_instructions] at absent
          contradiction
      · cases p
        simp [TranslationValidation.Protocol.instructions]
  | primitive kind decoded continuation ih =>
      cases kind <;>
        simp only [certify, TranslationValidation.readPrefix, primitive,
          Option.bind_some, Bind.bind]
      all_goals
        split
        · rename_i bad
          rw [decoded] at bad
          contradiction
        · exact bind_some _ _ ih (fun _ ↦ rfl)
  | preparation decoded continuation ih =>
      simp only [certify, TranslationValidation.readPrefix]
      split
      · rename_i bad
        rw [decoded] at bad
        contradiction
      · exact bind_some _ _ ih (fun _ ↦ rfl)
  | guard selected inside continuation ia ib =>
      simp only [certify, TranslationValidation.readPrefix]
      split
      · rename_i bad
        rw [selected] at bad
        contradiction
      · exact bind_some _ _ ia (fun _ ↦ bind_some _ _ ib (fun _ ↦ rfl))
  | @range budget fuel ctx name lo hi body rest tail trees steps continuation ia ib =>
      have loop := iterations_accepted (certify gadgets budget fuel)
        (fun i ↦ { ctx with environment := { ctx.environment with
          vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } }) body.spine 0
        (ctx.environment.eval hi - ctx.environment.eval lo) (by
          intro i hi
          change (certify gadgets budget fuel
            { ctx with environment := { ctx.environment with
              vars := (name, ctx.environment.eval lo + (0 + i)) :: ctx.environment.vars } }
            body.spine).isSome = true
          rw [Nat.zero_add]
          exact ia i hi)
      simp only [certify, TranslationValidation.readPrefix]
      exact bind_some _ _ loop (fun _ ↦ bind_some _ _ ib (fun _ ↦ rfl))
  | call resolved body continuation ia ib =>
      simp only [certify, TranslationValidation.readPrefix]
      split
      · rename_i bad
        rw [resolved] at bad
        contradiction
      · rename_i pair found
        have equal := Except.ok.inj (resolved.symm.trans found)
        cases equal
        exact bind_some _ _ ia (fun _ ↦ bind_some _ _ ib (fun _ ↦ rfl))

theorem tree_eq (d : Derivation gadgets budget fuel ctx input tree) :
    ((certify gadgets budget fuel ctx input).get (accepted d)).tree = tree := by
  have first := ((certify gadgets budget fuel ctx input).get (accepted d)).expands
  rw [d.expands] at first
  exact (Except.ok.inj first).symm

#verify_clean iterations_accepted
#verify_clean accepted
#verify_clean tree_eq

end FormalRV.Compile.TargetDerivationComplete
