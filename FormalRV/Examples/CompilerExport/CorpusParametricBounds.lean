import FormalRV.Examples.CompilerExport.CorpusParametricFixtures
import FormalRV.Compile.Execution.Dynamic.DynamicFileScope
import FormalRV.Compile.Execution.CheckedExecution

/-! Bounds of actual parsed Examples/QParamPPM programs for every parameter valuation.
The old witness base=0 concealed a missing base term in the declared quantum width. -/
namespace FormalRV.CompilerExportTests.CorpusParametricBounds

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation
open FormalRV.Shor.Program.GateLang

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def environment (count base : Nat) : Environment := { vars := [("n", count), ("base", base)] }

def expanded (source : FormalRV.QParamQEC.Syntax.SourceFile) (count base : Nat) :=
  SourceExecution.expand source.gadgets 8
    (CheckedExecution.sourceContext (environment count base)) (source.progBody.getD .nop)

theorem sequence_bounds (width : Nat) (actions : List SourceExecution.Action)
    (inside : ∀ action ∈ actions, DynamicFileScope.sourceBounds width action = true) :
    DynamicFileScope.sourceBounds width (SourceExecution.sequence actions) = true := by
  induction actions with
  | nil => rfl
  | cons action rest ih =>
      simp only [SourceExecution.sequence, DynamicFileScope.sourceBounds,
        inside action (by simp), Bool.true_and]
      exact ih (fun a ha ↦ inside a (by simp [ha]))

theorem addressed_pairs (count base trip : Nat) (inside : trip < count) :
    base + trip < base + 2 * count ∧ base + count + trip < base + 2 * count := by omega

theorem loop_bounds (count base : Nat) :
    DynamicFileScope.sourceBounds (base + 2 * count)
      (expanded CorpusLoopMerge.source count base) = true := by
  simp only [expanded, CorpusLoopMerge.source, Option.getD_some, SourceExecution.expand,
    SourceExecution.expandBody]
  apply sequence_bounds
  intro action member
  obtain ⟨trip, inside, rfl⟩ := List.mem_map.mp member
  have hi : trip < count := by
    simpa [CheckedExecution.sourceContext, environment, Instrument.Context.index, nexpr_eval]
      using! List.mem_range.mp inside
  simp [DynamicFileScope.sourceBounds, DynamicFileScope.dataFactor,
    CheckedExecution.sourceContext, environment, Instrument.Context.site,
    Instrument.Context.index, nexpr_eval, addressed_pairs count base trip hi]

theorem gadget_bounds (count base : Nat) :
    DynamicFileScope.sourceBounds (base + 2 * count)
      (expanded CorpusGadgetLoop.source count base) = true := by
  simp only [expanded, CorpusGadgetLoop.source, Option.getD_some, SourceExecution.expand,
    SourceExecution.expandBody]
  apply sequence_bounds
  intro action member
  obtain ⟨trip, inside, rfl⟩ := List.mem_map.mp member
  have hi : trip < count := by
    simpa [CheckedExecution.sourceContext, environment, Instrument.Context.index, nexpr_eval]
      using! List.mem_range.mp inside
  simp [DynamicFileScope.sourceBounds, DynamicFileScope.dataFactor,
    CheckedExecution.sourceContext, environment, Instrument.Context.site,
    Instrument.Context.called, Instrument.mapAt, Instrument.Context.index, nexpr_eval,
    List.find?, SourceExecution.expandBody, idxVar,
    addressed_pairs count base trip hi]

/-- The universal bounds are checked against the parsed header, including its base offset. -/
theorem loop_declared_bounds (count base : Nat) :
    DynamicFileScope.sourceBounds
      ((CorpusLoopMerge.source.progQubits.getD (.lit 0)).eval
        (environment count base).vars (environment count base).arrays)
      (expanded CorpusLoopMerge.source count base) = true := by
  simpa [CorpusLoopMerge.source, environment, nexpr_eval] using! loop_bounds count base

/-- Gadget formal arguments and the actual identity placement preserve the declared bounds. -/
theorem gadget_declared_bounds (count base : Nat) :
    DynamicFileScope.sourceBounds
      ((CorpusGadgetLoop.source.progQubits.getD (.lit 0)).eval
        (environment count base).vars (environment count base).arrays)
      (expanded CorpusGadgetLoop.source count base) = true := by
  simpa [CorpusGadgetLoop.source, environment, nexpr_eval] using! gadget_bounds count base

theorem old_loop_width_refused :
    DynamicFileScope.sourceBounds 2 (expanded CorpusLoopMerge.source 1 1) = false := by
  decide +kernel

theorem old_gadget_width_refused :
    DynamicFileScope.sourceBounds 2 (expanded CorpusGadgetLoop.source 1 1) = false := by
  decide +kernel

#verify_clean sequence_bounds
#verify_clean addressed_pairs
#verify_clean loop_bounds
#verify_clean gadget_bounds
#verify_clean loop_declared_bounds
#verify_clean gadget_declared_bounds
#verify_clean old_loop_width_refused
#verify_clean old_gadget_width_refused

end FormalRV.CompilerExportTests.CorpusParametricBounds
