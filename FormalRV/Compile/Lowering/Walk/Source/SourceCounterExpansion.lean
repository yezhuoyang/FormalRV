import FormalRV.Compile.Lowering.Walk.Source.SourceCounterContext

/-!
# Source expansion under an irrelevant administrative counter

This module proves that source expansion is unchanged by an irrelevant administrative counter: the
relation `Relates` on expanded actions is kept by `sequence` and `body`. Leaf agreement is
restricted to the names that the leaf reads; guards retain their exact evaluated record address. The
empty-gadget endpoint `emptyGadgets` covers any source fuel and preserves unresolved-call errors,
and `hidden` applies it to a context with the counter added.
-/

namespace FormalRV.Compile.SourceCounterExpansion

open FormalRV.QParamPPM
open SourceCounterContext (Apart)
open SourceExecution (Action expandBody expand)

inductive Relates : Action → Action → Prop where
  | skip : Relates .skip .skip
  | leaf (context : Apart counter a b) (free : counter ∉ source.scalarNames) :
      Relates (.leaf a source) (.leaf b source)
  | seq (first : Relates a c) (second : Relates b d) : Relates (.seq a b) (.seq c d)
  | guard (address : a.index site.idx = b.index site.idx) (inside : Relates first second) :
      Relates (.guard a site first) (.guard b site second)
  | guardNot (address : a.index site.idx = b.index site.idx) (inside : Relates first second) :
      Relates (.guardNot a site first) (.guardNot b site second)
  | error : Relates (.error reason) (.error reason)

theorem Relates.symm (related : Relates a b) : Relates b a := by
  induction related with
  | skip => exact .skip
  | leaf context free => exact .leaf context.symm free
  | seq first second ia ib => exact .seq ia ib
  | guard address inside ih => exact .guard address.symm ih
  | guardNot address inside ih => exact .guardNot address.symm ih
  | error => exact .error

theorem sequence (indices : List Nat) (a b : Nat → Action)
    (inside : ∀ i ∈ indices, Relates (a i) (b i)) :
    Relates (SourceExecution.sequence (indices.map a))
      (SourceExecution.sequence (indices.map b)) := by
  induction indices with
  | nil => exact .skip
  | cons i rest ih =>
      exact .seq (inside i List.mem_cons_self)
        (ih (fun j member ↦ inside j (List.mem_cons_of_mem _ member)))

theorem body (callsA callsB : SourceExecution.CallExpansion)
    (calls : ∀ a b, Apart counter a b → ∀ name args placement,
      counter ∉ (QParamPPMAST.call name args placement).scalarNames →
      Relates (callsA a name args placement) (callsB b name args placement))
    (a b : Instrument.Context) (same : Apart counter a b) (source : QParamPPMAST)
    (free : counter ∉ source.scalarNames) :
    Relates (expandBody callsA a source) (expandBody callsB b source) := by
  induction source generalizing a b with
  | nop => exact .skip
  | app first second ia ib =>
      simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
      exact .seq (ia a b same free.1) (ib a b same free.2)
  | cond site source ih =>
      simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
      exact .guard (same.index site.idx free.1) (ih a b same free.2)
  | condNot site source ih =>
      simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
      exact .guardNot (same.index site.idx free.1) (ih a b same free.2)
  | embed off source ih =>
      simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
      exact ih _ _ (same.embedded off free.1) free.2
  | ite predicate first second ia ib =>
      simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
      simp only [expandBody, same.predicate predicate free.1.1]
      split
      · exact ia a b same free.1.2
      · exact ib a b same free.2
  | forRange name lo hi source ih | forRangeH name lo hi source ih =>
      simp only [QParamPPMAST.scalarNames, List.mem_cons, List.mem_append, not_or] at free
      simp only [expandBody, same.index lo free.2.1.1, same.index hi free.2.1.2]
      apply sequence
      intro i _
      exact ih _ _ (same.binder name (b.index lo + i)) free.2.2
  | forRangeDown name hi source ih =>
      simp only [QParamPPMAST.scalarNames, List.mem_cons, List.mem_append, not_or] at free
      simp only [expandBody, same.index hi free.2.1]
      apply sequence
      intro i _
      exact ih _ _ (same.binder name i) free.2.2
  | call name args placement => exact calls a b same name args placement free
  | gate | rot | meas | measP | frameP | frameC | prepMagic | ppmRot | parityC | prepAutoCcz =>
      exact .leaf same free

theorem emptyGadgets (fuel : Nat) (a b : Instrument.Context) (same : Apart counter a b)
    (source : QParamPPMAST) (free : counter ∉ source.scalarNames) :
    Relates (expand [] fuel a source) (expand [] fuel b source) := by
  cases fuel with
  | zero => exact body _ _ (by intros; exact .error) a b same source free
  | succ fuel => exact body _ _ (by intros; exact .error) a b same source free

theorem hidden (fuel : Nat) (ctx : Instrument.Context) (counter : String) (value : Nat)
    (source : QParamPPMAST) (free : counter ∉ source.scalarNames) :
    Relates (expand [] fuel ctx source)
      (expand [] fuel { ctx with env := (counter, value) :: ctx.env } source) :=
  emptyGadgets fuel _ _ (SourceCounterContext.hidden ctx counter value) source free

#verify_clean Relates.symm
#verify_clean sequence
#verify_clean body
#verify_clean emptyGadgets
#verify_clean hidden

end FormalRV.Compile.SourceCounterExpansion
