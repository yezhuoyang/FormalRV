import FormalRV.Compile.SyntaxComparison.TargetShapeInversion
import FormalRV.Compile.Lowering.Resources.ReservationTraversal

/-!
# Finite body contracts for retained QEC calls

This module defines finite body contracts for a graph of retained QEC calls. A call uses its
declared entry/exit contract (`Calls`), not a proof for its expanded child, and `Body` and `Closed`
state the local body obligations. `sound` shows that closing the finite graph discharges all calls
by induction on the actual decoder budget, including recursive calls; `optional` handles parameter
branches over an empty loop. This is partial correctness: failed or exhausted decoding is never
certified.

Native admission has to construct these contracts from its checked plans. The graph closure premise
`Closed` is a local body obligation, not by itself an accepted-plan theorem.
-/

namespace FormalRV.Compile.ResourceContract

open FormalRV.QParamQEC.Syntax TranslationValidation
open ReservationTraversal (Bases Ordered Windows Derivation)
open TargetExecution (Context)
open GuardedTargetExecution (Action)

abbrev Calls := Context → Gadget → Bases → Bases → Prop

inductive Body (calls : Calls) (gadgets : List Gadget) :
    Context → List Prog → Bases → Bases → Prop where
  | nil : Body calls gadgets ctx [] base base
  | protocol (p : Protocol)
      (leafBounds : Windows start middle (DynamicFileScope.collect
        [.measurement ctx.environment (ctx.frame.protocol ctx.logicalFamily p)]))
      (tail : Body calls gadgets ctx rest middle finish) :
      Body calls gadgets ctx (p.instructions ++ rest) start finish
  | primitive (p : PrimitiveSyntaxComparison.Data)
      (leafBounds : Windows start middle (DynamicFileScope.collect [p.action ctx]))
      (tail : Body calls gadgets ctx rest middle finish) :
      Body calls gadgets ctx (.stmt p.statement :: rest) start finish
  | preparation (species : FormalRV.QParamPPM.MagicSpecies) (band : Band)
      (leafBounds : Windows start middle (DynamicFileScope.collect [.preparation species
        ctx.logicalFamily ((ValidationTraversal.offsetBand ctx.frame.logical band).at
          ctx.environment)]))
      (tail : Body calls gadgets ctx rest middle finish) :
      Body calls gadgets ctx (.stmt (.alloc .logical band) ::
        .stmt (LocalLowering.delivery species band) :: rest) start finish
  | guard (selected : selectors.mapM ctx.selector = .ok pairs)
      (inside : Body calls gadgets ctx body.spine start middle)
      (tail : Body calls gadgets ctx rest middle finish) :
      Body calls gadgets ctx (.guard selectors body :: rest) start finish
  | range (cursor : Nat → Bases)
      (steps : ∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
        Body calls gadgets { ctx with environment := { ctx.environment with
          vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } }
          body.spine (cursor i) (cursor (i + 1)))
      (tail : Body calls gadgets ctx rest
        (cursor (ctx.environment.eval hi - ctx.environment.eval lo)) finish) :
      Body calls gadgets ctx (.forRange name lo hi body :: rest) (cursor 0) finish
  | call (resolved : TargetExecution.called gadgets ctx name args = .ok (inside, gadget))
      (contract : calls inside gadget start middle)
      (tail : Body calls gadgets ctx rest middle finish) :
      Body calls gadgets ctx (.call name args :: rest) start finish
  | reserve (inside : Body calls gadgets ctx input lo hi)
      (lower : Ordered start lo) (upper : Ordered hi finish) :
      Body calls gadgets ctx input start finish

/-- Only local bodies, with calls left abstract, are needed to close the graph. -/
def Closed (calls : Calls) (gadgets : List Gadget) : Prop :=
  ∀ ctx gadget start finish, calls ctx gadget start finish →
    Body calls gadgets ctx gadget.gbody.spine start finish

/-- Parameter branches reserve the same interval when the selected loop is empty. -/
theorem optional (atMostOne : ctx.environment.eval hi - ctx.environment.eval lo ≤ 1)
    (ordered : Ordered start middle)
    (steps : ∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
      Body calls gadgets { ctx with environment := { ctx.environment with
        vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } }
        body.spine start middle)
    (tail : Body calls gadgets ctx rest middle finish) :
    Body calls gadgets ctx (.forRange name lo hi body :: rest) start finish := by
  let cursor (i : Nat) := if i = 0 then start else middle
  have entry : cursor 0 = start := rfl
  rw [← entry]
  apply Body.range cursor
  · intro i inside
    have first : i = 0 := by omega
    simpa only [cursor, first, ↓reduceIte, Nat.zero_add] using! steps i inside
  · apply Body.reserve tail _ (Ordered.refl _)
    dsimp only [cursor]
    split
    · exact ordered
    · exact Ordered.refl _

/-- The same finite graph covers all scalar/table environments and all successful budgets.
No recursively expanded child resource certificate occurs in the premises. -/
theorem sound (closed : Closed calls gadgets)
    (contract : Body calls gadgets ctx input start finish)
    (decoded : TargetComposition.Derivation gadgets budget fuel ctx input tree) :
    Derivation start tree finish := by
  induction budget generalizing fuel ctx input start finish tree with
  | zero => cases decoded
  | succ budget ih =>
      induction contract generalizing tree with
      | nil => cases decoded; exact .skip _
      | protocol p leafBounds tail _ =>
          obtain ⟨next, ⟨rest⟩, rfl⟩ := TargetShapeInversion.protocol p decoded
          exact .seq (.atom leafBounds) (ih tail rest)
      | primitive p leafBounds tail _ =>
          obtain ⟨next, ⟨rest⟩, rfl⟩ := TargetShapeInversion.primitive p decoded
          exact .seq (.atom leafBounds) (ih tail rest)
      | preparation species band leafBounds tail _ =>
          obtain ⟨next, ⟨rest⟩, rfl⟩ := TargetShapeInversion.preparation species band decoded
          exact .seq (.atom leafBounds) (ih tail rest)
      | guard selected inside tail _ _ =>
          obtain ⟨inner, next, ⟨child⟩, ⟨rest⟩, rfl⟩ :=
            TargetShapeInversion.guard selected decoded
          exact .seq (.guard (ih inside child)) (ih tail rest)
      | range cursor steps tail _ _ =>
          obtain ⟨trees, next, children, ⟨rest⟩, rfl⟩ := TargetShapeInversion.range decoded
          exact .seq (ReservationTraversal.sequence cursor trees _ (fun i hi ↦
            ih (steps i hi) (Classical.choice (children i hi)))) (ih tail rest)
      | call resolved required tail _ =>
          cases fuel with
          | zero => cases decoded
          | succ fuel =>
              obtain ⟨inside, gadget, inner, next, found, ⟨child⟩, ⟨rest⟩, rfl⟩ :=
                TargetShapeInversion.call decoded
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (resolved.symm.trans found))
              exact .seq (ih (closed _ _ _ _ required) child) (ih tail rest)
      | reserve inside lower upper sameBudget =>
          exact .reserve (sameBudget decoded) lower upper

#verify_clean sound
#verify_clean optional
end FormalRV.Compile.ResourceContract
