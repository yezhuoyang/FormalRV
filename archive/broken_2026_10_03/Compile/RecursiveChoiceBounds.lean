import FormalRV.Compile.RecursiveChoiceCorrect
import FormalRV.Compile.HierarchicalFile
import FormalRV.Compile.CursorReachability

/-! Derive all four resource-window checks for the actually selected retained choice syntax.
Unused arms leave holes in a window; no occupied band is fabricated for those holes. -/
namespace FormalRV.Compile

open TranslationValidation (Environment)
open ReservationTraversal (Window Windows Ordered)

theorem ReservationTraversal.Window.widen (valid : Window lo hi bands)
    (lower : start ≤ lo) (upper : hi ≤ finish) : Window start finish bands :=
  ⟨fun b member ↦ ⟨lower.trans (valid.1 b member).1,
    (valid.1 b member).2.1, (valid.1 b member).2.2.trans upper⟩, valid.2⟩

theorem ReservationTraversal.Windows.widen (valid : Windows lo hi bands)
    (lower : Ordered start lo) (upper : Ordered hi finish) : Windows start finish bands :=
  ⟨lower.trans (valid.ordered.trans upper), valid.physical.widen lower.1 upper.1,
    valid.records.widen lower.2.1 upper.2.1,
    valid.syndrome.widen lower.2.2.1 upper.2.2.1,
    valid.logical.widen lower.2.2.2 upper.2.2.2⟩

theorem EnvironmentTransport.Equivalent.bases (h : Equivalent a b) (state : LocalLowering.State) :
    LocalLowering.bases a state = LocalLowering.bases b state := by
  simp only [LocalLowering.bases, h.eval]

namespace RecursiveChoice

open FormalRV.QParamPPM
open LocalLowering (Config State bases)
open HierarchicalLowering (SparseInvariant)
open GuardedPreparationCursor (Cursor)
open ChoiceSpine (Fresh yesName noName)

theorem selected_atoms (cfg : Config) (env : Environment) (serial : Nat)
    (guard : FormalRV.QEC.Parametric.IdxExpr) (first second : Output) (selected : Bool)
    (count : env.eval guard = if selected then 1 else 0) :
    GuardedTargetExecution.atoms ((Output.choice serial guard first second).tree cfg env) =
      GuardedTargetExecution.atoms ((if selected then first else second).tree cfg
        (ChoiceSyntax.selectedEnvironment env (yesName serial) (noName serial) selected)) := by
  simpa only [CursorReachability.atoms_spine] using
    congrArg (List.flatMap GuardedTargetExecution.atoms)
      (selected_spine cfg env serial guard first second selected count)

theorem Lowered.windows (d : Lowered cfg state serial source result) (env : Environment)
    (ctx : Instrument.Context) (decls : List (String × String × Nat)) (input : Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.output.Conditions cfg env decls) (fresh : Fresh env)
    (valid : SparseInvariant cfg env ctx state input) :
    Windows (bases env state) (bases env result.after)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (result.output.tree cfg env))) := by
  induction d generalizing env ctx input with
  | «local» accepted => exact HierarchicalLowering.resource_windows accepted env
  | @embed cfg state serial offset index body result indexed inside insideIH =>
      simpa only [Output.tree_embedded] using
        insideIH env (ctx.embedded offset) input positive rounds
          ((result.output.conditions_embedded cfg env index decls).mpr conditions)
          fresh ⟨valid.bound, valid.exact.embedded indexed⟩
  | guard indexed selected inside insideIH =>
      simpa only [Output.tree, GuardedTargetExecution.atoms, List.append_nil] using
        insideIH env ctx input positive rounds conditions fresh valid
  | seq left right firstIH secondIH =>
      have first := firstIH env ctx input positive rounds conditions.1 fresh valid
      obtain ⟨middle, replay, invariants, histories⟩ :=
        left.correct env ctx decls [] 0 [input] positive rounds conditions.1 fresh
          (by simp) (by intro c member; rcases List.mem_singleton.mp member with rfl; exact valid)
      obtain ⟨cursor, member⟩ := List.exists_mem_of_ne_nil middle (replay.nonempty (by simp))
      have second := secondIH env ctx cursor positive rounds conditions.2 fresh
        (invariants cursor member)
      simpa only [Output.tree, TargetContinuation.atoms_attach, ReservationTraversal.collect_append]
        using first.append second
  | @choice cfg state serial predicate guard first second a b indexed left right leftIH rightIH =>
      let chosen := ChoiceSyntax.selectedEnvironment env (yesName serial) (noName serial)
        (predicate.eval ctx.env ctx.aenv)
      have equivalent : EnvironmentTransport.Equivalent chosen env :=
        ChoiceSyntax.selected_equivalent env (yesName serial) (noName serial) _
          (fresh serial).1 (fresh serial).2
      have chosenValid := equivalent.symm.sparse valid
      have chosenFresh := fresh_transport equivalent.symm fresh
      have count := ProductionPredicate.scope_sound valid.exact.bindings.scope indexed
      rw [selected_atoms cfg env serial guard a.output b.output _ count]
      cases selected : predicate.eval ctx.env ctx.aenv with
      | true =>
          have inside := leftIH chosen ctx input positive rounds
            (a.output.conditions_transport equivalent.symm conditions.1) chosenFresh chosenValid
          have widened := inside.widen (Ordered.refl _) (right.ordered chosen)
          rw [equivalent.bases, equivalent.bases] at widened
          simpa only [selected, if_true, chosen] using widened
      | false =>
          have inside := rightIH chosen ctx input positive rounds
            (b.output.conditions_transport equivalent.symm conditions.2) chosenFresh
            (ChoiceContext.second_entry chosenValid (left.ordered chosen))
          have widened := inside.widen (left.ordered chosen) (Ordered.refl _)
          rw [equivalent.bases, equivalent.bases] at widened
          simpa only [selected, Bool.false_eq_true, if_false, chosen] using widened

#verify_clean selected_atoms
#verify_clean Lowered.windows

end RecursiveChoice

#verify_clean ReservationTraversal.Window.widen
#verify_clean ReservationTraversal.Windows.widen
#verify_clean EnvironmentTransport.Equivalent.bases

end FormalRV.Compile
