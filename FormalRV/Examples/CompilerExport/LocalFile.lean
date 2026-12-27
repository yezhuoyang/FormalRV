import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringScope
import FormalRV.Examples.CompilerExport.LocalSequence

/-! Construct complete structural checks for the local reference output of a real parsed
source. The index is arbitrary; source bounds and generated headers are proved here instead
of supplied as successful checker results. OCaml refinement is still a separate obligation. -/
namespace FormalRV.CompilerExportTests.LocalFile

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation LocalLowering LocalSequence LocalSequenceFixture
open FormalRV.QParamQEC.Syntax (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem header (i : Nat) : InputHeader cfg source (environment i) := by
  refine ⟨by decide +kernel, rfl, ?_, by decide, by decide, by decide,
    ?_, rfl, rfl⟩
  · intro name member
    have same : name = "i" := List.mem_singleton.mp member
    subst name
    rfl
  · change ValidationTraversal.codeSelectionMatches "surface" 1 cfg.code = true
    decide +kernel

theorem operands_valid (env : Environment) :
    ∀ item ∈ result.items, OperandConditions cfg env item.op := by
  intro item member
  have valid := conditions env item member
  cases hop : item.op with
  | measure factors reg index =>
      simp only [hop, LocalConditions] at valid
      exact ⟨valid.1, valid.2.2⟩
  | prepare species index | frame factors | conditional band factors => trivial
  | rotation spec => simpa only [hop, OperandConditions, LocalConditions] using! valid

theorem data_within (i : Nat) :
    DataWithin 1 (CheckedExecution.sourceContext (environment i)) body := by
  intro factor member isData
  simp [operands, body, source] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try { cases isData }
  exact ⟨0, rfl, by decide⟩

def generated : File := result.file cfg source (.lit 1)

noncomputable def constructed (i fuel : Nat) :
    FileReceipt cfg (environment i) source (.lit 1) result fuel :=
  file_correct cfg (environment i) source body (.lit 1) result fuel
    (header i) rfl rfl rfl lowers (entry i) (operands_valid _) (data_within i) rfl rfl rfl

theorem capacities (i : Nat) :
    (environment i).eval (generated.progAnc.getD (.lit 0)) = 9 ∧
    (environment i).eval (generated.progC.getD (.lit 0)) = 6 ∧
    (environment i).eval result.after.bindings.next = 4 := by
  change (9 = 9 ∧ 6 = 6 ∧ 4 = 4)
  decide

def tree (i : Nat) := GuardedTargetExecution.sequence (result.actions cfg (environment i))
def expansion (i : Nat) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (environment i)) body

def actualExpansion (i : Nat) := GuardedTargetExecution.expand target.gadgets 192 8
  (CheckedExecution.targetContext (environment i)) target.body.spine

/-- All four resource namespaces agree with the actual OCaml output for every source index. -/
theorem actual_bands (i : Nat) :
    (actualExpansion i).map (fun tree ↦ DynamicFileScope.collect
      (GuardedTargetExecution.atoms tree)) = .ok (result.bands cfg (environment i)) := by rfl

theorem actual_capacities (i : Nat) :
    (environment i).eval (target.progAnc.getD (.lit 0)) =
        (environment i).eval (generated.progAnc.getD (.lit 0)) ∧
      (environment i).eval (target.progC.getD (.lit 0)) =
        (environment i).eval (generated.progC.getD (.lit 0)) := by
  exact ⟨rfl, rfl⟩

theorem undersized_physical : DynamicFileScope.check source
    { generated with progAnc := some (.lit 8) } (environment 0) (expansion 0) (tree 0) = false :=
  by decide +kernel

theorem undersized_records : DynamicFileScope.check source
    { generated with progC := some (.lit 5) } (environment 0) (expansion 0) (tree 0) = false :=
  by decide +kernel

theorem undersized_logical : DynamicFileScope.check source
    { generated with progFormals := [.fam cfg.code.name (.lit 1) cfg.dataFamily,
      .fam cfg.code.name (.lit 3) cfg.ancillaFamily] }
    (environment 0) (expansion 0) (tree 0) = false := by decide +kernel

#verify_clean header
#verify_clean operands_valid
#verify_clean data_within
#verify_clean constructed
#verify_clean capacities
#verify_clean actual_bands
#verify_clean actual_capacities
#verify_clean undersized_physical
#verify_clean undersized_records
#verify_clean undersized_logical

end FormalRV.CompilerExportTests.LocalFile
