import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalSyntax

/-!
# Export growth and allocation windows of hierarchical lowering

The recursive lowering walk constructs export growth and allocation windows together, as the structure
`Safety` states. `Lowered.safety`, `safety` and `resource_windows` prove it for accepted lowering; nested
guards preserve the original outer suffix and reserve every syntactic preparation.
-/

namespace FormalRV.Compile.HierarchicalLowering

open TranslationValidation (Environment)
open LocalLowering (Config State)

structure Safety (cfg : Config) (env : Environment) (before : State) (result : Result) : Prop where
  growth : LocalLowering.Growth env before result.summary
  windows : ReservationTraversal.Windows (LocalLowering.bases env before)
    (LocalLowering.bases env result.after) (result.summary.bands cfg env)

theorem Lowered.safety (d : Lowered cfg state program result) (env : Environment) :
    Safety cfg env state result := by
  induction d with
  | «local» accepted =>
      exact ⟨LocalLowering.growth _ env _ _ _ accepted,
        LocalLowering.resource_windows _ env _ _ _ accepted⟩
  | embed indexed inside insideIH => exact ⟨insideIH.growth, insideIH.windows⟩
  | seq left right firstIH secondIH =>
      refine ⟨firstIH.growth.append secondIH.growth, ?_⟩
      simpa only [Result.summary, Output.items, LocalLowering.Result.bands,
        List.map_append, ReservationTraversal.collect_append] using!
          firstIH.windows.append secondIH.windows
  | guard indexed selected inside insideIH =>
      refine ⟨⟨?_, ?_, insideIH.growth.reserved⟩, insideIH.windows⟩
      · obtain ⟨newer, shape⟩ := insideIH.growth.ports
        exact ⟨newer.map GuardExports.port, LocalLowering.close_ports shape⟩
      · obtain ⟨newer, shape⟩ := insideIH.growth.records
        exact ⟨newer.map GuardExports.record, LocalLowering.close_records shape⟩

theorem safety (accepted : lower cfg state program = .ok result) (env : Environment) :
    Safety cfg env state result := (derive cfg state program result accepted).safety env

theorem resource_windows (accepted : lower cfg state program = .ok result) (env : Environment) :
    ReservationTraversal.Windows (LocalLowering.bases env state)
      (LocalLowering.bases env result.after)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (result.output.tree cfg env))) := by
  simpa only [Output.bands] using! (safety accepted env).windows

#verify_clean Lowered.safety
#verify_clean safety
#verify_clean resource_windows

end FormalRV.Compile.HierarchicalLowering
