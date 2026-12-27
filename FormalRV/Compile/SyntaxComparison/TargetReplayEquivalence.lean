import FormalRV.Compile.Lowering.Scoped.TargetReplayTransport
import FormalRV.Compile.Target.TargetDerivationFuel

/-!
# Equivalence of successful target derivations

This module composes independent representation changes and compares successful target derivations
without assuming equal syntax budgets. It proves that atom compatibility is reflexive, transitive and
symmetric (`atom_refl`, `atom_trans`, `atom_symm`), that flat relations compose (`flat_trans`), and
`decoding_unique`.
-/

namespace FormalRV.Compile.TargetReplayEquivalence

open TranslationValidation (Environment)
open DynamicPreparationMatch (spine)
open TargetReplayTransport (AtomCompatible Relates)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atom_refl (a : TargetExecution.Action) : AtomCompatible code decls a a := by
  cases a <;> simp [AtomCompatible]

theorem atom_trans (ab : AtomCompatible code decls a b) (bc : AtomCompatible code decls b c) :
    AtomCompatible code decls a c := by
  cases a <;> cases b <;> cases c <;> simp_all [AtomCompatible]

theorem atom_symm (ab : AtomCompatible code decls a b) : AtomCompatible code decls b a := by
  cases a <;> cases b <;> simp_all [AtomCompatible]

theorem flat_trans (ab : List.Forall₂ (Relates code decls) left middle)
    (bc : List.Forall₂ (Relates code decls) middle right)
    (flat : ∀ x ∈ middle, ∃ a, x = GuardedTargetExecution.Action.atom a) :
    List.Forall₂ (Relates code decls) left right := by
  induction ab generalizing right with
  | nil => cases bc; exact .nil
  | @cons a b left middle same rest ih =>
      obtain ⟨value, rfl⟩ := flat b List.mem_cons_self
      cases same with
      | atom first =>
          cases bc with
          | cons second tail =>
              cases second with
              | atom second =>
                  exact .cons (.atom (atom_trans first second))
                    (ih tail (fun x member ↦ flat x (List.mem_cons_of_mem _ member)))

theorem decoding_unique
    (a : TargetComposition.Derivation gadgets ba fuel ctx input left)
    (b : TargetComposition.Derivation gadgets bb fuel ctx input right) : left = right := by
  have aa := TargetFuel.expand_le gadgets ctx input (largerBudget := max ba bb)
    (Nat.le_max_left _ _) (Nat.le_refl fuel) a.expands
  have bb := TargetFuel.expand_le gadgets ctx input (largerBudget := max ba bb)
    (Nat.le_max_right _ _) (Nat.le_refl fuel) b.expands
  exact Except.ok.inj (aa.symm.trans bb)

#verify_clean atom_trans
#verify_clean atom_refl
#verify_clean atom_symm
#verify_clean flat_trans
#verify_clean decoding_unique

end FormalRV.Compile.TargetReplayEquivalence
