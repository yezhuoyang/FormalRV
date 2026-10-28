import FormalRV.Compile.Lowering.Walk.Recursive.RecursiveChoiceFile
import FormalRV.Examples.CompilerExport.ChoiceSpine
import FormalRV.Examples.CompilerExport.NestedChoiceFixture

/-! Nested retained choices from an actual OCaml export. The symbolic proof covers every
natural parameter and source fuel; finite quantum checks also inspect the actual emitted file.
The outer false arm contains another choice, and all arms contain runtime-guarded writes. -/
namespace FormalRV.CompilerExportTests.NestedChoice

open FormalRV.Compile FormalRV.QParamPPM
open NestedChoiceFixture
open ChoiceRecords (environment context start)
open TranslationValidation (Environment)
open AddressedPauliMatrix
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def cfg : LocalLowering.Config := { code := target.codes[0] }
def body := source.progBody.getD .nop
def fallback : RecursiveChoice.Result := ⟨{}, 0, .local ChoiceRecords.fallback⟩
def result := (RecursiveChoice.lower cfg {} 0 body).toOption.getD fallback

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

theorem capacities (n : Nat) : result.nextName = 2 ∧
    (environment n).eval result.after.bindings.next = 7 ∧
    (environment n).eval result.after.physical = 15 ∧
    (environment n).eval result.after.record = 10 := by
  change 2 = 2 ∧ 7 = 7 ∧ 15 = 15 ∧ 10 = 10
  decide

def inventory : List TranslationValidation.GroundFactor :=
  ("LogicData", 0, 0, .z) :: (List.range 7).map (fun i ↦ ("LogicalAncilla", i, 0, .z))

def generated := result.file cfg source (.lit 1)

theorem header_input (n : Nat) : LocalLowering.InputHeader cfg source (environment n) := by
  refine ⟨by decide +kernel, rfl, ?_, by decide, by decide, by decide, ?_, rfl, rfl⟩
  · intro name member
    have same : name = "n" := List.mem_singleton.mp member
    subst name
    rfl
  · change ValidationTraversal.codeSelectionMatches "surface" 1 cfg.code = true
    decide +kernel

theorem generated_header (n : Nat) :
    ValidationTraversal.validateHeader source generated (environment n) =
      .ok ⟨cfg.code, body, 1, 7⟩ :=
  RecursiveChoice.generated_header cfg source (environment n) (.lit 1) result
    (header_input n) rfl rfl rfl

def loops : FormalRV.QParamQEC.Syntax.Prog →
    List (String × FormalRV.QEC.Parametric.IdxExpr × FormalRV.QEC.Parametric.IdxExpr)
  | .forRange name lo hi body => (name, lo, hi) :: loops body
  | .seq first second => loops first ++ loops second
  | .guard _ body => loops body
  | _ => []

theorem actual_loop_bounds : loops generated.body = loops target.body := by decide +kernel

def actual (n : Fin 3) := FileQuantum.certify source target (environment n) rfl 8 1 6
  ChoiceRecordsQuantum.place inventory 40 8 40
def produced (n : Fin 3) := FileQuantum.certify source generated (environment n) rfl 8 1 6
  ChoiceRecordsQuantum.place inventory result.output.budget 8 result.output.budget

theorem actual_accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel
theorem produced_accepted : ∀ n, (produced n).toOption.isSome = true := by decide +kernel

def certificate (n : Fin 3) := (actual n).toOption.get (actual_accepted n)

theorem actual_correct (n : Fin 3) (budget fuel : Nat) (hb : 40 ≤ budget) (hf : 8 ≤ fuel)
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

def corrupted (missingPlus : Bool) (n : Fin 3) :=
  FileQuantum.certify source
    { target with body := ChoiceRecordsQuantum.corrupt missingPlus target.body }
    (environment n) rfl 8 1 6 ChoiceRecordsQuantum.place inventory 40 8 40

theorem mutations_rejected : ∀ missingPlus n,
    (corrupted missingPlus n).toOption.isSome = false := by decide +kernel

#verify_clean lowered
#verify_clean conditions
#verify_clean constructed
#verify_clean decoded
#verify_clean capacities
#verify_clean actual_accepted
#verify_clean produced_accepted
#verify_clean actual_loop_bounds
#verify_clean header_input
#verify_clean generated_header
#verify_clean actual_correct
#verify_clean mutations_rejected

end FormalRV.CompilerExportTests.NestedChoice
