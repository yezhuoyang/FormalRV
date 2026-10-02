import FormalRV.Examples.CompilerExport.NestedChoice
import FormalRV.Examples.CompilerExport.GuardNestedChoiceFixture

/-! An actual runtime guard enclosing nested parameter choices and further runtime guards.
Skipped outcomes have no new active bindings; a later preparation fills the reserved gap. -/
namespace FormalRV.CompilerExportTests.GuardNestedChoice

open FormalRV.Compile FormalRV.QParamPPM
open GuardNestedChoiceFixture
open ChoiceRecords (environment context start)
open TranslationValidation (Environment)
open AddressedPauliMatrix
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def cfg : LocalLowering.Config := { code := target.codes[0] }
def body := source.progBody.getD .nop
def result := (RecursiveChoice.lower cfg {} 0 body).toOption.getD NestedChoice.fallback

theorem lowered : RecursiveChoice.lower cfg {} 0 body = .ok result := rfl

instance (op : LocalLowering.Op) (env : Environment) :
    Decidable (LocalLowering.LocalConditions cfg env target.mergedDecls op) := by
  cases op <;> dsimp [LocalLowering.LocalConditions]
  all_goals infer_instance

instance outputConditions (env : Environment) : (output : RecursiveChoice.Output) →
    Decidable (output.Conditions cfg env target.mergedDecls)
  | .local result => by
      dsimp [RecursiveChoice.Output.Conditions, LocalLowering.Result.Conditions]
      infer_instance
  | .guard _ body => outputConditions env body
  | .seq first second | .choice _ _ first second =>
      letI := outputConditions env first
      letI := outputConditions env second
      show Decidable (first.Conditions cfg env target.mergedDecls ∧
        second.Conditions cfg env target.mergedDecls) from inferInstance

theorem conditions (n : Nat) : result.output.Conditions cfg (environment n) target.mergedDecls := by
  apply of_decide_eq_true
  change decide (result.output.Conditions cfg (environment 0) target.mergedDecls) = true
  decide +kernel

theorem constructed (n fuel : Nat) : ∃ after,
    SparseReplay.Derivation cfg.code target.mergedDecls [start n]
      (SourceExecution.expand source.gadgets fuel (context n) body)
      (DynamicPreparationMatch.spine (result.output.tree cfg (environment n))) after ∧
    (∀ c ∈ after,
      HierarchicalLowering.SparseInvariant cfg (environment n) (context n) result.after c) ∧
    ContextHistory.Branches (environment n) {} result.after [start n] after :=
  RecursiveChoice.correct cfg {} 0 body result lowered (environment n) (context n)
    target.mergedDecls source.gadgets fuel [start n] (by decide +kernel) (by decide +kernel)
    (conditions n) (ChoiceSpine.fresh n) (by simp)
    (by intro c member; rcases List.mem_singleton.mp member with rfl; exact ChoiceRecords.entry n)

theorem decoded (n fuel : Nat) : GuardedTargetExecution.expand target.gadgets result.output.budget
    fuel (LocalLowering.targetContext cfg (environment n)) (result.output.program cfg).spine =
      .ok (result.output.tree cfg (environment n)) :=
  (result.output.decoding cfg (environment n) target.gadgets fuel).expands

def guarded := match body with
  | .app _ (.app _ (.app guarded _)) => guarded
  | _ => .nop
def guardedResult :=
  (RecursiveChoice.lower cfg ChoiceRecords.measured.after 0 guarded).toOption.getD
  NestedChoice.fallback

theorem guarded_lowered : RecursiveChoice.lower cfg ChoiceRecords.measured.after 0 guarded =
    .ok guardedResult := rfl

theorem guarded_exports :
    (SymbolicPorts.resolve (.lit 0) guardedResult.after.bindings.ports).isOk = true ∧
    (SymbolicPorts.resolve (.lit 1) guardedResult.after.bindings.ports).isOk = false ∧
    (SymbolicPorts.resolve (.lit 2) guardedResult.after.bindings.ports).isOk = false ∧
    (SymbolicPorts.resolve (.lit 3) guardedResult.after.bindings.ports).isOk = false ∧
    (SymbolicRecordLookup.resolve .c (.lit 1)
      guardedResult.after.bindings.records).isOk = false := by
  decide +kernel

theorem selected_ceiling (n : Fin 3) :
    SparseReplay.ceiling (guardedResult.output.tree cfg (environment n)) = 4 + n := by
  fin_cases n <;> rfl

def generated := result.file cfg source (.lit 1)

def actual (n : Fin 3) := FileQuantum.certify source target (environment n) rfl 8 1 6
  ChoiceRecordsQuantum.place NestedChoice.inventory 48 8 48

def produced (n : Fin 3) := FileQuantum.certify source generated (environment n) rfl 8 1 6
  ChoiceRecordsQuantum.place NestedChoice.inventory result.output.budget 8 result.output.budget

theorem actual_accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel
theorem produced_accepted : ∀ n, (produced n).toOption.isSome = true := by decide +kernel
theorem actual_loop_bounds : NestedChoice.loops generated.body =
    NestedChoice.loops target.body := by decide +kernel

def certificate (n : Fin 3) := (actual n).toOption.get (actual_accepted n)

theorem actual_correct (n : Fin 3) (budget fuel : Nat) (hb : 48 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate n).inputWidth) :
    let c := certificate n
    let start : GuardedObservation.State (Density 8) :=
      ⟨DynamicFileStructure.initialCursor (environment n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (environment n)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 6) source.gadgets fuel
        (context n) body ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 1) (sourceWidth := 6)
        c.structural initial)) :=
  FileFuel.correct (certificate n) budget fuel hb hf initial outcomes ρ

def corrupted (missingPlus : Bool) (n : Fin 3) := FileQuantum.certify source
  { target with body := ChoiceRecordsQuantum.corrupt missingPlus target.body }
  (environment n) rfl 8 1 6 ChoiceRecordsQuantum.place NestedChoice.inventory 48 8 48

theorem mutations_rejected : ∀ missingPlus n,
    (corrupted missingPlus n).toOption.isSome = false := by decide +kernel

#verify_clean lowered
#verify_clean conditions
#verify_clean constructed
#verify_clean decoded
#verify_clean guarded_lowered
#verify_clean guarded_exports
#verify_clean selected_ceiling
#verify_clean actual_accepted
#verify_clean produced_accepted
#verify_clean actual_loop_bounds
#verify_clean actual_correct
#verify_clean mutations_rejected

end FormalRV.CompilerExportTests.GuardNestedChoice
