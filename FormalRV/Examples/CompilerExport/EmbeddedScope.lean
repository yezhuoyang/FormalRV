import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalCoverage
import FormalRV.Examples.CompilerExport.EmbeddedScopeFixture

/-! Actual OCaml nested embeddings, with a guarded preparation and a caller continuation.
Placement and whole-file construction quantify over the source offset. -/
namespace FormalRV.CompilerExportTests.EmbeddedScope

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation HierarchicalLowering EmbeddedScopeFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : LocalLowering.Config := { code := target.codes[0] }
def body := source.progBody.getD .nop
def environment (offset : Nat) : Environment := { vars := [("off", offset)] }
def result := (lower cfg {} body).toOption.getD ⟨{}, .local ⟨{}, []⟩⟩
def generated := result.file cfg source (.add (.var "off") (.lit 2))

theorem lowered : lower cfg {} body = .ok result := rfl

theorem header (offset : Nat) : LocalLowering.InputHeader cfg source (environment offset) := by
  refine ⟨by decide +kernel, rfl, ?_, by decide, by decide, by decide, ?_, rfl, rfl⟩
  · intro name member
    have same : name = "off" := List.mem_singleton.mp member
    subst name
    rfl
  · change ValidationTraversal.codeSelectionMatches "surface" 1 cfg.code = true
    decide +kernel

theorem entry (offset : Nat) : LocalLowering.Invariant cfg (environment offset)
    (CheckedExecution.sourceContext (environment offset)) {}
    (DynamicFileStructure.initialCursor (environment offset)) := by
  refine ⟨⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordComposition.Tracks.empty _ _, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext name
    by_cases same : name = "off"
    · simp [CheckedExecution.sourceContext, environment, same]
    · have different : (name == "off") = false := beq_eq_false_iff_ne.mpr same
      simp [CheckedExecution.sourceContext, environment, List.lookup, same, Ne.symm, different]
  · intro wire; rfl
  · intro pair member; simp [DynamicFileStructure.initialCursor] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro serial equal
    have length := congrArg String.length equal
    simp [cfg, String.length_append] at length
    change 15 + serial.repr.length = 14 at length
    omega

theorem operands (env : Environment) :
    ∀ item ∈ result.output.items, LocalLowering.OperandConditions cfg env item.op := by
  intro item member
  change item ∈ [_, _, _, _, _] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals simp [LocalLowering.OperandConditions, groundTarget, Environment.eval,
    nexpr_eval, LocalLowering.Config.embedded, cfg, target,
    Nat.mod_one]

theorem data_within (offset : Nat) : LocalLowering.DataWithin (offset + 2)
    (CheckedExecution.sourceContext (environment offset)) body := by
  intro factor member isData
  simp [LocalLowering.operands, LocalLowering.embeddedFactor, body, source] at member
  rcases member with rfl | rfl | rfl
  · refine ⟨offset + 1, ?_, by omega⟩
    simp [Instrument.Context.site, Instrument.Context.index, CheckedExecution.sourceContext,
      environment, nexpr_eval]
  · exact ⟨0, rfl, by omega⟩
  · cases isData

noncomputable def constructed (offset fuel : Nat) :
    FileReceipt cfg (environment offset) source (.add (.var "off") (.lit 2)) result fuel :=
  file_correct cfg (environment offset) source body _ result fuel (header offset) rfl rfl rfl
    lowered (entry offset) (operands _) (data_within offset) rfl rfl rfl

theorem actual_bands (offset : Nat) : (GuardedTargetExecution.expand target.gadgets 40 8
    (CheckedExecution.targetContext (environment offset)) target.body.spine).map
      (fun tree ↦ DynamicFileScope.collect (GuardedTargetExecution.atoms tree)) =
        .ok (DynamicFileScope.collect
          (GuardedTargetExecution.atoms (result.output.tree cfg (environment offset)))) := rfl

theorem prepared_export :
    SymbolicPorts.resolve (.lit 0) result.after.bindings.ports = .ok (.lit 0) := rfl

#verify_clean lowered
#verify_clean header
#verify_clean entry
#verify_clean operands
#verify_clean data_within
#verify_clean constructed
#verify_clean actual_bands
#verify_clean prepared_export

end FormalRV.CompilerExportTests.EmbeddedScope
