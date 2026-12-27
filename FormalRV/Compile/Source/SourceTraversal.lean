import FormalRV.Compile.Source.SourceComposition
import FormalRV.Compile.Preparation.CanonicalPreparation
import FormalRV.Compile.Execution.Dynamic.DynamicFileScope

/-!
# Lifting local source obligations through source syntax

This module lifts local source obligations through the retained source syntax. The inductive `All`
holds a leaf predicate at every reachable leaf: calls use the actual callee lookup and placement, loop
obligations quantify over trips, and no expanded-tree check is an input to the induction. Runtime
guards require both branches to be admissible. `All.expanded` and `sequence` transfer it to the
expanded actions (`Holds`), and `LeafBounds`, `checks` and `All.bounds` instantiate it with the
numerical leaf bounds.
-/

namespace FormalRV.Compile.SourceTraversal

open FormalRV.QParamPPM

inductive All (leaf : Instrument.Context → QParamPPMAST → Prop) (gadgets : PPMGadgetEnv) :
    Nat → Instrument.Context → QParamPPMAST → Prop where
  | nop {fuel ctx} : All leaf gadgets fuel ctx .nop
  | atom {fuel ctx program} (kind : Instrument.IsLeaf program) (valid : leaf ctx program) :
      All leaf gadgets fuel ctx program
  | seq {fuel ctx a b} (first : All leaf gadgets fuel ctx a)
      (second : All leaf gadgets fuel ctx b) : All leaf gadgets fuel ctx (.app a b)
  | guard {fuel ctx site body} (inside : All leaf gadgets fuel ctx body) :
      All leaf gadgets fuel ctx (.cond site body)
  | embed {fuel ctx offset body} (inside : All leaf gadgets fuel (ctx.embedded offset) body) :
      All leaf gadgets fuel ctx (.embed offset body)
  | iteTrue {fuel ctx pred a b} (selected : pred.eval ctx.env ctx.aenv = true)
      (inside : All leaf gadgets fuel ctx a) : All leaf gadgets fuel ctx (.ite pred a b)
  | iteFalse {fuel ctx pred a b} (selected : pred.eval ctx.env ctx.aenv = false)
      (inside : All leaf gadgets fuel ctx b) : All leaf gadgets fuel ctx (.ite pred a b)
  | range {fuel ctx name lo hi body}
      (steps : ∀ i < ctx.index hi - ctx.index lo,
        All leaf gadgets fuel { ctx with env := (name, ctx.index lo + i) :: ctx.env } body) :
      All leaf gadgets fuel ctx (.forRange name lo hi body)
  | rangeH {fuel ctx name lo hi body}
      (steps : All leaf gadgets fuel ctx (.forRange name lo hi body)) :
      All leaf gadgets fuel ctx (.forRangeH name lo hi body)
  | descending {fuel ctx name hi body}
      (steps : ∀ i < ctx.index hi,
        All leaf gadgets fuel { ctx with env := (name, i) :: ctx.env } body) :
      All leaf gadgets fuel ctx (.forRangeDown name hi body)
  | call {fuel ctx name args placement gadget}
      (resolved : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (arity : gadget.params.length = args.length)
      (inside : All leaf gadgets fuel (ctx.called gadget args placement) gadget.body) :
      All leaf gadgets (fuel + 1) ctx (.call name args placement)

def Holds (leaf : Instrument.Context → QParamPPMAST → Prop) : SourceExecution.Action → Prop
  | .skip => True
  | .leaf ctx program => leaf ctx program
  | .seq a b => Holds leaf a ∧ Holds leaf b
  | .guard _ _ body => Holds leaf body
  | .guardNot _ _ body => Holds leaf body
  | .error _ => False

theorem sequence (leaf : Instrument.Context → QParamPPMAST → Prop)
    (actions : List SourceExecution.Action) :
    Holds leaf (SourceExecution.sequence actions) ↔ ∀ a ∈ actions, Holds leaf a := by
  induction actions with
  | nil => simp [SourceExecution.sequence, Holds]
  | cons a rest ih => simp [SourceExecution.sequence, Holds, ih]

theorem All.expanded (valid : All leaf gadgets fuel ctx program) :
    Holds leaf (SourceExecution.expand gadgets fuel ctx program) := by
  induction valid with
  | nop => rw [SourceComposition.expansion]; trivial
  | atom kind valid => rw [SourceExecution.expand_leaf _ _ _ _ kind]; exact valid
  | seq first second ih₁ ih₂ =>
      rw [SourceComposition.expansion] at *
      exact ⟨ih₁, ih₂⟩
  | guard inside ih => simpa only [SourceComposition.expansion] using! ih
  | embed inside ih => simpa only [SourceComposition.expansion] using! ih
  | iteTrue selected inside ih =>
      simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
        ite_eq_left rfl] using! ih
  | iteFalse selected inside ih =>
      simpa only [SourceComposition.expansion, SourceExecution.expandBody, selected,
        ite_eq_right Bool.false_ne_true] using! ih
  | range steps ih =>
      rw [SourceComposition.expansion, SourceExecution.expandBody, sequence]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      simpa only [SourceComposition.expansion] using! ih i (List.mem_range.mp hi)
  | rangeH steps ih =>
      simpa only [SourceComposition.expansion, SourceExecution.expandBody] using! ih
  | descending steps ih =>
      rw [SourceComposition.expansion, SourceExecution.expandBody, sequence]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      simpa only [SourceComposition.expansion] using! ih i
        (List.mem_range.mp (List.mem_reverse.mp hi))
  | call resolved arity inside ih =>
      rw [ParametricExpansion.source_call _ _ _ _ _ _ _ resolved arity]
      exact ih

def LeafBounds (dataWidth dataCapacity sourceWidth : Nat) (ctx : Instrument.Context)
    (program : QParamPPMAST) : Prop :=
  DynamicFileScope.sourceBounds dataWidth (.leaf ctx program) = true ∧
    CanonicalPreparation.checkLeaf dataCapacity sourceWidth ctx program = true

theorem checks (action : SourceExecution.Action)
    (valid : Holds (LeafBounds dataWidth dataCapacity sourceWidth) action) :
    DynamicFileScope.sourceBounds dataWidth action = true ∧
      CanonicalPreparation.check dataCapacity sourceWidth action = true := by
  induction action with
  | skip => exact ⟨rfl, rfl⟩
  | error reason => exact False.elim valid
  | leaf ctx program => exact valid
  | guard ctx site body ih => exact ih valid
  | guardNot ctx site body ih => exact ih valid
  | seq a b ih₁ ih₂ =>
      obtain ⟨ha, hb⟩ := valid
      obtain ⟨sa, ca⟩ := ih₁ ha
      obtain ⟨sb, cb⟩ := ih₂ hb
      simp only [DynamicFileScope.sourceBounds, CanonicalPreparation.check, sa, sb, ca, cb]
      exact ⟨rfl, rfl⟩

theorem All.bounds
    (valid : All (LeafBounds dataWidth dataCapacity sourceWidth) gadgets fuel ctx program) :
    DynamicFileScope.sourceBounds dataWidth (SourceExecution.expand gadgets fuel ctx program) =
      true ∧ CanonicalPreparation.check dataCapacity sourceWidth
        (SourceExecution.expand gadgets fuel ctx program) = true :=
  checks _ valid.expanded

#verify_clean sequence
#verify_clean All.expanded
#verify_clean checks
#verify_clean All.bounds

end FormalRV.Compile.SourceTraversal
