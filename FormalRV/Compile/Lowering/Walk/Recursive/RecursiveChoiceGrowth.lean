import FormalRV.Compile.Lowering.Walk.Recursive.RecursiveChoice

/-!
# Export growth of recursive choice lowering

Static export prefixes and reservation growth include both parameter arms, as `Lowered.growth` proves. The
resulting summary supports skipped runtime guards without asserting that their ports were prepared.
-/

namespace FormalRV.Compile.RecursiveChoice

open TranslationValidation (Environment)

theorem Lowered.growth (d : Lowered cfg state serial source result) (env : Environment) :
    LocalLowering.Growth env state result.summary := by
  induction d with
  | «local» accepted => exact (HierarchicalLowering.safety accepted env).growth
  | embed indexed inside insideIH => exact insideIH
  | seq left right firstIH secondIH => exact firstIH.append secondIH
  | guard indexed selected inside insideIH =>
      refine ⟨?_, ?_, insideIH.reserved⟩
      · obtain ⟨newer, shape⟩ := insideIH.ports
        exact ⟨newer.map GuardExports.port, LocalLowering.close_ports shape⟩
      · obtain ⟨newer, shape⟩ := insideIH.records
        exact ⟨newer.map GuardExports.record, LocalLowering.close_records shape⟩
  | @choice cfg state serial predicate guard first second a b indexed left right leftIH rightIH =>
      refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
      have hl := leftIH.reserved
      have hr := rightIH.reserved
      change env.eval b.after.bindings.next = env.eval state.bindings.next +
        (LocalLowering.Result.reservations ⟨b.after, a.output.items ++ b.output.items⟩)
      change env.eval b.after.bindings.next = env.eval a.after.bindings.next +
        b.summary.reservations at hr
      dsimp only [Result.summary] at hl
      rw [hr, hl]
      simp only [Result.summary, LocalLowering.Result.reservations, List.map_append,
        List.sum_append, Nat.add_assoc]

#verify_clean Lowered.growth

end FormalRV.Compile.RecursiveChoice
