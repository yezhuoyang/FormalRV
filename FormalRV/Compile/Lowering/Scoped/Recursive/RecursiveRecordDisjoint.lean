import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordHistory
import FormalRV.Compile.Lowering.Records.SymbolicSelectorRange
import FormalRV.Compile.Lowering.Records.LoopLatestWriter
import FormalRV.Compile.Lowering.Walk.Loop.LoopBinderContext

/-!
# Disjointness check for recursive writer histories

This module defines a sufficient, valuation-independent disjointness check for recursive writer histories:
`apart` compares a query index with one entry and `check` walks a summary, with soundness `apart_sound` and
`sound`. Queries stay outside loop binders. Strict natural inequalities allow, for example, a guarded family
writing `2*i+1` to preserve the caller's `c[0]`, for every trip count and guard outcome.
-/

namespace FormalRV.Compile.RecursiveRecordDisjoint

open FormalRV.QParamPPM (CReg)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Represents)
open SymbolicSelectorRange (leq)

def apart (reg : CReg) (query : IdxExpr) (entry : SymbolicRecordLookup.Entry) : Bool :=
  entry.reg != reg || leq (.add query (.lit 1)) entry.index ||
    leq (.add entry.index (.lit 1)) query

theorem apart_sound (accepted : apart reg query entry = true) (env : Environment) :
    ¬ (entry.reg = reg ∧ env.eval entry.index = env.eval query) := by
  intro same
  rcases Bool.or_eq_true_iff.mp accepted with first | second
  · rcases Bool.or_eq_true_iff.mp first with register | less
    · simp [same.1] at register
    · have bound := SymbolicSelectorRange.leq_sound less env
      change env.eval query + 1 ≤ env.eval entry.index at bound
      omega
  · have bound := SymbolicSelectorRange.leq_sound second env
    change env.eval entry.index + 1 ≤ env.eval query at bound
    omega

def check (reg : CReg) (query : IdxExpr) : Summary → Bool
  | .empty => true
  | .barrier registers => decide (reg ∉ registers)
  | .leaf (.scalar entry) => apart reg query entry
  | .leaf (.loop _) => false
  | .seq a b => check reg query a && check reg query b
  | .optional body | .shift _ body => check reg query body
  | .range binder _ _ body => IndexScope.absent binder query && check reg query body

theorem sound (summary : Summary) (accepted : check reg query summary = true)
    (env : Environment) (actual : List RecordLedger.Write) (valid : Represents env summary actual) :
    RecordLedger.latest reg (env.eval query) actual = none := by
  induction summary generalizing env actual with
  | empty => cases valid; rfl
  | barrier registers => cases valid with
    | barrier allowed =>
        exact RecursiveRecordSummary.latest_outside allowed (of_decide_eq_true accepted)
  | leaf entry =>
      cases entry with
      | scalar entry =>
          cases valid with
          | leaf represented =>
              obtain ⟨taken, _, rfl⟩ := represented
              have different := apart_sound accepted env
              cases outcome : taken 0 0 <;>
                simp [RecordFamilies.writes, SymbolicRecordLookup.writes, outcome,
                  RecordLedger.latest, RecordLedger.sameKey, different]
      | loop family => simp [check] at accepted
  | seq a b ia ib =>
      obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp accepted
      cases valid with
      | seq left right =>
          rw [RecordLedger.latest_append, ib second _ _ right, ia first _ _ left]
          rfl
  | optional body ih =>
      cases valid with
      | taken represented => exact ih accepted env _ represented
      | skipped => rfl
  | shift base body ih =>
      cases valid with
      | shift represented => rw [RecordLedger.latest_shifted, ih accepted _ _ represented]; rfl
  | range binder lo hi body ih =>
      obtain ⟨free, checked⟩ := Bool.and_eq_true_iff.mp accepted
      cases valid with
      | range chunks steps =>
          apply LoopLatestWriter.absent_rows
          intro i member
          have inside := List.mem_range.mp (List.mem_reverse.mp member)
          have result := ih checked _ _ (steps i inside)
          rwa [LoopBinderContext.eval_free env binder _ query free] at result

#verify_clean apart_sound
#verify_clean sound

end FormalRV.Compile.RecursiveRecordDisjoint
