import FormalRV.Compile.SyntaxComparison.FlatBodyComparison

/-!
# Decoded continuations recovered from leading target syntax

This module recovers decoded continuations from the exact leading target syntax, one theorem per
leading form: `protocol`, `primitive`, `preparation`, `guard`, `range` and `call`. These views
retain the original budgets and trees, so syntax comparison does not need new decoder hypotheses.
-/

namespace FormalRV.Compile.TargetShapeInversion

open FormalRV.QParamQEC.Syntax
open GuardedTargetExecution (Action)
open TargetComposition (Derivation)

theorem protocol (p : TranslationValidation.Protocol)
    (d : Derivation gadgets (budget + 1) fuel ctx (p.instructions ++ rest) tree) :
    ∃ tail, Nonempty (Derivation gadgets budget fuel ctx rest tail) ∧
      tree = .seq (.atom (.measurement ctx.environment
        (ctx.frame.protocol ctx.logicalFamily p))) tail := by
  cases p
  cases d with
  | protocol p continuation => exact ⟨_, ⟨continuation⟩, rfl⟩
  | primitive kind decoded continuation => cases kind

theorem primitive (p : PrimitiveSyntaxComparison.Data)
    (d : Derivation gadgets (budget + 1) fuel ctx (.stmt p.statement :: rest) tree) :
    ∃ tail, Nonempty (Derivation gadgets budget fuel ctx rest tail) ∧
      tree = .seq (.atom (p.action ctx)) tail := by
  cases p <;> cases d with
  | primitive kind decoded continuation =>
      have same := decoded.symm.trans (PrimitiveSyntaxComparison.Data.decoded _ ctx)
      cases Except.ok.inj same
      exact ⟨_, ⟨continuation⟩, rfl⟩

theorem preparation (species : FormalRV.QParamPPM.MagicSpecies) (band : Band)
    (d : Derivation gadgets (budget + 1) fuel ctx
      (.stmt (.alloc .logical band) :: .stmt (LocalLowering.delivery species band) :: rest) tree) :
    ∃ tail, Nonempty (Derivation gadgets budget fuel ctx rest tail) ∧
      tree = .seq (.atom (.preparation species ctx.logicalFamily
        ((ValidationTraversal.offsetBand ctx.frame.logical band).at ctx.environment))) tail := by
  cases d with
  | primitive kind decoded continuation => cases kind
  | preparation decoded continuation =>
      have same := decoded.symm.trans (FlatBodyComparison.delivery ctx species band)
      cases Except.ok.inj same
      exact ⟨_, ⟨continuation⟩, rfl⟩

theorem guard (selected : selectors.mapM ctx.selector = .ok pairs)
    (d : Derivation gadgets (budget + 1) fuel ctx (.guard selectors body :: rest) tree) :
    ∃ inner tail, Nonempty (Derivation gadgets budget fuel ctx body.spine inner) ∧
      Nonempty (Derivation gadgets budget fuel ctx rest tail) ∧
      tree = .seq (.guard pairs inner) tail := by
  cases d with
  | guard found inside continuation =>
      cases Except.ok.inj (found.symm.trans selected)
      exact ⟨_, _, ⟨inside⟩, ⟨continuation⟩, rfl⟩

theorem range
    (d : Derivation gadgets (budget + 1) fuel ctx (.forRange name lo hi body :: rest) tree) :
    ∃ trees tail,
      (∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
        Nonempty (Derivation gadgets budget fuel { ctx with environment := { ctx.environment with
          vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } }
          body.spine (trees i))) ∧
      Nonempty (Derivation gadgets budget fuel ctx rest tail) ∧
      tree = .seq (GuardedTargetExecution.sequence
        ((List.range (ctx.environment.eval hi - ctx.environment.eval lo)).map trees)) tail := by
  cases d with
  | range trees steps continuation => exact ⟨trees, _, fun i hi ↦ ⟨steps i hi⟩, ⟨continuation⟩, rfl⟩

theorem call
    (d : Derivation gadgets (budget + 1) (fuel + 1) ctx (.call name args :: rest) tree) :
    ∃ inside gadget inner tail,
      TargetExecution.called gadgets ctx name args = .ok (inside, gadget) ∧
      Nonempty (Derivation gadgets budget fuel inside gadget.gbody.spine inner) ∧
      Nonempty (Derivation gadgets budget (fuel + 1) ctx rest tail) ∧ tree = .seq inner tail := by
  cases d with
  | call resolved inside continuation => exact ⟨_, _, _, _, resolved, ⟨inside⟩, ⟨continuation⟩, rfl⟩

#verify_clean protocol
#verify_clean primitive
#verify_clean preparation
#verify_clean guard
#verify_clean range
#verify_clean call

end FormalRV.Compile.TargetShapeInversion
