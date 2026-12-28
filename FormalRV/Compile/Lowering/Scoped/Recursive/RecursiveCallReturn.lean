import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSubstitution
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordExtension

/-!
# Recursive record history returned from a callee

This module returns exactly the new recursive record history of a callee. The executable
`Certificate`, built by `generate`, checks substitution through nested binders before returning to
caller names; its `Certificate.execution`, `Certificate.returned` and `Certificate.tracked` show
that imported caller records are retained, including under guards and empty loops. Relocation is
separate: `Certificate.relocated` applies it once to the newly produced writes, never to the
imported caller store.
-/

namespace FormalRV.Compile.RecursiveCallReturn

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Tracks Represents)
open RecursiveRecordHistory (Execution)
open RecursiveRecordExtension (Extension since)
open ExecutionSimulation (Records)

structure Certificate (args : List (String × IdxExpr)) (before after : Summary) : Type where
  safe : RecursiveRecordSubstitution.checked args (since before after) = true

def generate (args : List (String × IdxExpr)) (before after : Summary) :
    Option (Certificate args before after) :=
  if safe : RecursiveRecordSubstitution.checked args (since before after) = true then
    some ⟨safe⟩ else none

def Certificate.summary (_ : Certificate args before after) : Summary :=
  RecursiveRecordSubstitution.substitute args (since before after)

theorem Certificate.execution (certificate : Certificate args before after)
    (extension : Extension (CallSubstitution.bind env args) before after input output) :
    Execution env certificate.summary input output :=
  RecursiveRecordSubstitution.execution env args _ certificate.safe extension.execution

theorem Certificate.returned (certificate : Certificate args before after)
    (extension : Extension (CallSubstitution.bind env args) before after input output)
    (caller : Summary) :
    Extension env caller (.seq caller certificate.summary) input output :=
  .push .same (certificate.execution extension)

theorem Certificate.tracked (certificate : Certificate args before after)
    (extension : Extension (CallSubstitution.bind env args) before after input output)
    (tracked : Tracks env caller input) :
    Tracks env (.seq caller certificate.summary) output :=
  (certificate.returned extension caller).tracks tracked

/-- Local-frame callee writes are relocated once onto an independently tracked caller store. -/
theorem Certificate.relocated (certificate : Certificate args before after)
    (extension : Extension (CallSubstitution.bind env args) before after localInput localOutput)
    (caller : Summary) (input : Records) (base : IdxExpr) :
    ∃ writes, Represents (CallSubstitution.bind env args) (since before after) writes ∧
      Extension env caller (.seq caller (.shift base certificate.summary)) input
        (RecordLedger.apply (writes.map (RecordLedger.shifted (env.eval base))) input) := by
  obtain ⟨writes, represented, _⟩ := extension.execution
  refine ⟨writes, represented, .push .same ?_⟩
  exact ⟨_, .shift (RecursiveRecordSubstitution.represents env args _ certificate.safe
    represented), rfl⟩

#verify_clean generate
#verify_clean Certificate.execution
#verify_clean Certificate.returned
#verify_clean Certificate.tracked
#verify_clean Certificate.relocated

end FormalRV.Compile.RecursiveCallReturn
