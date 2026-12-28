import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordHistory

/-!
# Suffix extension of recursive record contexts

This module recovers exactly the writes appended to a recursive record context: `depth`, `suffix`
and `since` read the suffix of a summary. Guard return must weaken only this suffix, since imported
records remain unconditional. The inductive relation `Extension` connects the syntactic suffix to
actual predecessor stores, including nested loop families, with `Extension.execution`,
`Extension.tracks`, `Extension.trans`, `Extension.taken` and `skipped`.
-/

namespace FormalRV.Compile.RecursiveRecordExtension

open TranslationValidation (Environment)
open ExecutionSimulation (Records)
open RecursiveRecordSummary (Summary Tracks)
open RecursiveRecordHistory (Execution)

def depth : Summary → Nat
  | .seq before _ => depth before + 1
  | _ => 0

def suffix : Nat → Summary → Summary
  | n + 1, .seq before added => .seq (suffix n before) added
  | _, _ => .empty

def since (before after : Summary) : Summary :=
  suffix (depth after - depth before) after

inductive Extension (env : Environment) : Summary → Summary → Records → Records → Prop where
  | same : Extension env before before input input
  | push (previous : Extension env before middle input interim)
      (added : Execution env chunk interim output) :
      Extension env before (.seq middle chunk) input output

theorem Extension.ordered (extension : Extension env before after input output) :
    depth before ≤ depth after := by
  induction extension with
  | same => exact le_rfl
  | push previous added ih => simp only [depth]; omega

theorem since_self (before : Summary) : since before before = .empty := by
  simp only [since, Nat.sub_self, suffix]

theorem since_seq (ordered : depth before ≤ depth middle) (added : Summary) :
    since before (.seq middle added) = .seq (since before middle) added := by
  have count : depth middle + 1 - depth before = (depth middle - depth before) + 1 := by omega
  simp only [since, depth, count, suffix]

theorem Extension.execution (extension : Extension env before after input output) :
    Execution env (since before after) input output := by
  induction extension with
  | same => exact ⟨[], since_self _ ▸ .empty, rfl⟩
  | push previous added ih =>
      rw [since_seq previous.ordered]
      exact ih.seq added

theorem Extension.tracks (extension : Extension env before after input output)
    (tracked : Tracks env before input) : Tracks env after output := by
  induction extension with
  | same => exact tracked
  | push previous added ih => exact added.tracks (ih tracked)

theorem Extension.trans (first : Extension env before middle input interim)
    (second : Extension env middle after interim output) :
    Extension env before after input output := by
  induction second with
  | same => exact first
  | push previous added ih => exact .push (ih first) added

theorem Extension.taken (extension : Extension env before after input output) :
    Extension env before (.seq before (.optional (since before after))) input output := by
  obtain ⟨actual, represented, same⟩ := extension.execution
  exact .push .same ⟨actual, .taken represented, same⟩

theorem skipped (env : Environment) (before after : Summary) (input : Records) :
    Extension env before (.seq before (.optional (since before after))) input input :=
  .push .same ⟨[], .skipped, rfl⟩

#verify_clean Extension.ordered
#verify_clean since_self
#verify_clean since_seq
#verify_clean Extension.execution
#verify_clean Extension.tracks
#verify_clean Extension.trans
#verify_clean Extension.taken
#verify_clean skipped

end FormalRV.Compile.RecursiveRecordExtension
