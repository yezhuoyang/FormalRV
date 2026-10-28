import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordExtension

/-!
# Recursive record summary of a parameter choice

This module defines the exact choice return `join`: both syntactic arm summaries are retained, but only the
selected arm contributes writes (`left`, `right`). Imported history is outside both optional arm summaries.
-/

namespace FormalRV.Compile.RecursiveRecordChoice

open RecursiveRecordSummary (Summary)
open RecursiveRecordExtension (Extension since)
open RecursiveRecordHistory (Execution)

def join (before left right : Summary) : Summary :=
  .seq before (.seq (.optional (since before right)) (.optional (since before left)))

theorem left (extension : Extension env before after input output) (right : Summary) :
    Extension env before (join before after right) input output := by
  obtain ⟨actual, represented, same⟩ := extension.execution
  have skipped : Execution env (.optional (since before right)) input input :=
    ⟨[], .skipped, rfl⟩
  exact .push .same (skipped.seq ⟨actual, .taken represented, same⟩)

theorem right (extension : Extension env before after input output) (left : Summary) :
    Extension env before (join before left after) input output := by
  obtain ⟨actual, represented, same⟩ := extension.execution
  have taken : Execution env (.optional (since before after)) input output :=
    ⟨actual, .taken represented, same⟩
  exact .push .same (taken.seq ⟨[], .skipped, rfl⟩)

#verify_clean left
#verify_clean right

end FormalRV.Compile.RecursiveRecordChoice
