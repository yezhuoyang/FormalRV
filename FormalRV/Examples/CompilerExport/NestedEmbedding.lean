import FormalRV.Examples.CompilerExport.NestedChoice
import FormalRV.Examples.CompilerExport.NestedEmbeddingFixture

/-! An actual nested-choice export shifted to data wire one, followed by a caller measurement
on wire zero. This exercises entry and return placement with an entangled data spectator. -/
namespace FormalRV.CompilerExportTests.NestedEmbedding

open FormalRV.Compile FormalRV.QParamPPM
open NestedEmbeddingFixture
open ChoiceRecords (environment context start)
open TranslationValidation AddressedPauliMatrix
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
  apply result.output.conditions_iff.mpr
  intro item member
  change item ∈ [_, _, _, _, _, _, _, _, _, _, _, _] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [LocalLowering.LocalConditions, groundTarget, Environment.eval,
    nexpr_eval, cfg, LocalLowering.Config.embedded,
    LocalLowering.typeName]
  all_goals decide +kernel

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

def place : Placement := fun address _ ↦
  if address.1 = "LogicData" then address.2 else 2 + address.2
def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicData", 1, 0, .z)] ++
    (List.range 7).map (fun i ↦ ("LogicalAncilla", i, 0, .z))
def generated := result.file cfg source (.lit 2)
def actual (n : Fin 3) := FileQuantum.certify source target (environment n) rfl 9 2 7
  place inventory 48 8 48
def produced (n : Fin 3) := FileQuantum.certify source generated (environment n) rfl 9 2 7
  place inventory result.output.budget 8 result.output.budget

theorem actual_accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel
theorem produced_accepted : ∀ n, (produced n).toOption.isSome = true := by decide +kernel
theorem actual_loop_bounds : NestedChoice.loops generated.body =
    NestedChoice.loops target.body := by decide +kernel

#verify_clean lowered
#verify_clean conditions
#verify_clean constructed
#verify_clean decoded
#verify_clean actual_accepted
#verify_clean produced_accepted
#verify_clean actual_loop_bounds

end FormalRV.CompilerExportTests.NestedEmbedding
