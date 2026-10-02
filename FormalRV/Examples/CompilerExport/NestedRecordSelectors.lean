import FormalRV.Compile.RecursiveRecordSelector
import FormalRV.Examples.CompilerExport.NestedRecordSummaries

/-! Symbolic selectors for the actual OCaml nested-loop summary. Selection produces one
parametric band without expanding either loop. The proof covers every positive trip count,
every guard pattern and arbitrary incoming records. Controls exercise empty last iterations,
uncertain overwrites and capture by a producer's binder. -/
namespace FormalRV.CompilerExportTests.NestedRecordSelectors

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open RecursiveRecordSelector (Read resolve)
open NestedRecordSummaries (summary environment actual cRow inside)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def scope : List SymbolicSelectorRange.Bound := [⟨"n", .lit 1, .add (.var "n") (.lit 1)⟩]

def candidate := (resolve scope .c (.lit 0) [] summary).toOption

theorem accepted : candidate.isSome = true := by decide +kernel

def receipt := candidate.get accepted

theorem selected : receipt.1.isSome = true := by decide +kernel

def band := receipt.1.get selected

def selector : Read scope .c (.lit 0) [] summary (some band) := by
  unfold band
  rw [Option.some_get selected]
  exact receipt.2

theorem scope_held (n : Nat) : SymbolicSelectorRange.Holds (environment (n + 1)) scope := by
  intro b member
  obtain rfl := List.mem_singleton.mp member
  simp [environment, TranslationValidation.Environment.eval, nexpr_eval]

theorem correct (n : Nat) (taken : Nat → Nat → Bool) (initial : ExecutionSimulation.Records) :
    (RecordLedger.apply (actual (n + 1) taken) initial).lookup .c 0 =
      some (band.at (environment (n + 1))) :=
  selector.execution (environment (n + 1)) (scope_held n)
    ⟨actual (n + 1) taken, NestedRecordSummaries.all_histories (n + 1) taken, rfl⟩

theorem last_writer (n : Nat) :
    band.at (environment (n + 1)) = cRow.band.at (inside (n + 1) n n) := by
  exact Option.some.inj ((correct n (fun _ _ ↦ false) {}).symm.trans
    (NestedRecordSummaries.actual_lookup n (fun _ _ ↦ false) {}))

theorem missing_nonempty_refused :
    (resolve [] .c (.lit 0) [] summary).toOption.isSome = false := by decide +kernel

theorem uncertain_record_refused :
    (resolve scope .m (.lit 0) [] summary).toOption.isSome = false := by decide +kernel

def scalar : RecursiveRecordSummary.Summary :=
  .leaf (.scalar ⟨.c, .lit 0, ⟨.var "i", .add (.var "i") (.lit 1)⟩, true⟩)

def shadowed : RecursiveRecordSummary.Summary :=
  .range "i" (.lit 0) (.lit 3) (.range "i" (.lit 0) (.var "i") scalar)

theorem shadowed_bound_accepted :
    ((resolve [] .c (.lit 0) [] shadowed).toOption.map (fun r ↦ r.1.map
      (fun b ↦ b.at ({} : TranslationValidation.Environment)))) = some (some (1, 2)) := by
  decide +kernel

theorem captured_query_refused :
    (resolve [] .c (.var "i") [] shadowed).toOption.isSome = false := by decide +kernel

theorem empty_range_misses :
    ((resolve [] .c (.lit 0) [] (.range "i" (.lit 2) (.lit 1) scalar)).toOption.map
      (fun r ↦ r.1.isNone)) = some true := by decide +kernel

def emptyLastInner : RecursiveRecordSummary.Summary :=
  .range "i" (.lit 0) (.lit 2)
    (.range "j" (.lit 0) (.sub (.lit 1) (.var "i")) scalar)

theorem empty_last_iteration_refused :
    (resolve [] .c (.lit 0) [] emptyLastInner).toOption.isSome = false := by decide +kernel

theorem earlier_writer_exists :
    RecursiveRecordSummary.read {} .c 0 emptyLastInner = .ok (some (0, 1)) := by decide +kernel

theorem possible_overwrite_refused :
    (resolve [] .c (.lit 0) [] (.seq scalar (.optional scalar))).toOption.isSome = false := by
  decide +kernel

#verify_clean accepted
#verify_clean selected
#verify_clean selector
#verify_clean scope_held
#verify_clean correct
#verify_clean last_writer
#verify_clean missing_nonempty_refused
#verify_clean uncertain_record_refused
#verify_clean shadowed_bound_accepted
#verify_clean captured_query_refused
#verify_clean empty_range_misses
#verify_clean empty_last_iteration_refused
#verify_clean earlier_writer_exists
#verify_clean possible_overwrite_refused

end FormalRV.CompilerExportTests.NestedRecordSelectors
