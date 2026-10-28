import FormalRV.Examples.CompilerExport.RotationContext
import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalSparse

/-! Apply constructed sparse lowering to the real rotation/guard source fixture after an
arbitrary unused logical allocation prefix. No replay checker success is a premise. -/
namespace FormalRV.CompilerExportTests.SparseHierarchy

open FormalRV.Compile FormalRV.QParamPPM
open HierarchicalLowering
open TranslationValidation (Environment)
open RotationContext (cfg body)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def environment (exponent gap : Nat) : Environment :=
  { vars := [("e", exponent), ("gap", gap)] }
def state : LocalLowering.State := { bindings := { next := .var "gap" } }
def result := (lower cfg state body).toOption.getD ⟨{}, .local ⟨{}, []⟩⟩

theorem lowered : lower cfg state body = .ok result := rfl

theorem entry (e gap : Nat) : SparseInvariant cfg (environment e gap)
    (CheckedExecution.sourceContext (environment e gap)) state
    (DynamicFileStructure.initialCursor (environment e gap)) := by
  refine ⟨Nat.zero_le _, ?_⟩
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_,
    (RotationContext.entry e).names⟩
  · funext name
    by_cases he : name = "e"
    · subst name
      simp [CheckedExecution.sourceContext, environment, List.lookup]
    · by_cases hg : name = "gap"
      · subst name
        simp [CheckedExecution.sourceContext, environment, List.lookup]
      · have heq : (name == "e") = false := beq_eq_false_iff_ne.mpr he
        have hgq : (name == "gap") = false := beq_eq_false_iff_ne.mpr hg
        simp [CheckedExecution.sourceContext, environment, List.lookup, he, hg, Ne.symm, heq, hgq]
  · intro wire; rfl
  · intro pair member
    simp [staticCursor, DynamicFileStructure.initialCursor] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member

theorem operands (e gap : Nat) : ∀ item ∈ result.output.items,
    LocalLowering.OperandConditions cfg (environment e gap) item.op := by
  have checked : result.output.items.all
      (fun item ↦ decide (LocalLowering.OperandConditions cfg
        (environment e gap) item.op)) = true := by
    change result.output.items.all
      (fun item ↦ decide (LocalLowering.OperandConditions cfg (environment 0 0) item.op)) = true
    decide +kernel
  exact fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked item member)

theorem constructed (e gap fuel : Nat) :
    (SparseReplay.certifyAll cfg.code (result.summary.declarations cfg)
      [DynamicFileStructure.initialCursor (environment e gap)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment e gap)) body)
      (result.output.tree cfg (environment e gap))).isSome = true ∧
    GuardedTargetExecution.expand [] result.output.budget fuel
      (LocalLowering.targetContext cfg (environment e gap)) (result.output.program cfg).spine =
      .ok (result.output.tree cfg (environment e gap)) := by
  apply sparse_compilation cfg (environment e gap)
    (CheckedExecution.sourceContext (environment e gap)) (result.summary.declarations cfg)
    [] [] fuel state body _ result (by decide +kernel) (by decide +kernel) lowered
    (LocalLowering.generated_conditions cfg (environment e gap) result.summary (operands e gap))
    (List.cons_ne_nil _ _)
  intro cursor member
  rcases List.mem_singleton.mp member with rfl
  exact entry e gap

theorem returned (e gap fuel : Nat) : ∃ after,
    SparseReplay.Derivation cfg.code (result.summary.declarations cfg)
      [DynamicFileStructure.initialCursor (environment e gap)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment e gap)) body)
      (DynamicPreparationMatch.spine (result.output.tree cfg (environment e gap))) after ∧
    ∀ cursor ∈ after, SparseInvariant cfg (environment e gap)
      (CheckedExecution.sourceContext (environment e gap)) result.after cursor := by
  apply sparse_correct cfg (environment e gap)
    (CheckedExecution.sourceContext (environment e gap)) (result.summary.declarations cfg)
    [] fuel state body _ result (by decide +kernel) (by decide +kernel) lowered
    (LocalLowering.generated_conditions cfg (environment e gap) result.summary (operands e gap))
    (List.cons_ne_nil _ _)
  intro cursor member
  rcases List.mem_singleton.mp member with rfl
  exact entry e gap

#verify_clean lowered
#verify_clean entry
#verify_clean operands
#verify_clean constructed
#verify_clean returned

end FormalRV.CompilerExportTests.SparseHierarchy
