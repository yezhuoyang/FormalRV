import FormalRV.Examples.Grover.CompilationScope
import FormalRV.Examples.Grover.CompiledSpec
import FormalRV.Examples.Grover.ScopedCompilation
import FormalRV.Examples.Grover.CompiledResources
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Semantics.ApproximateObligation

/-! The strict macro reads all eight verification clauses and the actual error annotations
from the shipped Grover program. Input checks inspect the source and allocated target. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace FormalRV.Examples.Grover.CompilationInputChecks
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Examples.Grover.ActualParsedOutcomes
open FormalRV.Examples.Grover.Spec (groverEnv)
open FormalRV.Examples.Grover.ScopedArtifact

qppm_compilation_def reviewed from "FormalRV/Examples/Grover/Grover.qppm" for "program"

theorem row_pin : reviewed = SpecTargets.groverProgram := rfl
theorem defs_pin : reviewed_defs = grDefs := rfl
theorem declarations_pin : reviewed_checks = QParamSpecPPM.CompilationChecks.all := rfl
theorem declarations_complete : QParamSpecPPM.CompilationChecks.complete reviewed_checks = true := by decide
theorem outcome_budget_pin : reviewed_outcomeError = none := rfl
theorem same_clauses : SameClauses grProgramReq reviewed := by constructor <;> rfl

theorem context_for (dim n k s anc rec : Nat) :
    ApproximateObligation.ContextFor dim (groverEnv n k s anc rec) []
      (context dim n k s anc rec) := by
  refine ⟨rfl,?_,?_⟩
  · intro name hn
    simp only [groverEnv,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      simp [context,ctxOf,natEnv,Ctx.lookupVar,groverEnv,nexpr_eval]
  · simp

theorem source_scope : ScopedCompilation.source.wellScoped ["n","k","s","anc","rec"] [] = true := by
  decide

theorem context_and_inputs (dim n k s anc rec AB MB M : Nat) :
    ApproximateObligation.ContextFor dim (groverEnv n k s anc rec) [] (context dim n k s anc rec) ∧
    ApproximateObligation.circProgramInputsBound (groverEnv n k s anc rec) [] ScopedCompilation.source ∧
    ∀ c, targetCircuit AB MB M = some c →
      ApproximateObligation.circProgramInputsBound (groverEnv n k s anc rec) [] c :=
  ⟨context_for dim n k s anc rec,source_scope,target_scope AB MB M⟩

theorem quantum_budget (F dim n k s anc rec : Nat) (post : Assertion)
    (hp : reviewed.ensures = some post) :
    errorWellFormed grDefs F (context dim n k s anc rec) post ∧
      errorValue grDefs F (context dim n k s anc rec) post = 0 := by
  have hnone : post.err = none := by
    have h : reviewed.ensures.bind Assertion.err = none := rfl
    simpa [hp] using h
  simp [errorWellFormed,errorArraysBound,errorInputsSupplied,errorValue,hnone]

#verify_clean declarations_complete
#verify_clean same_clauses
#verify_clean context_and_inputs
#verify_clean quantum_budget
end FormalRV.Examples.Grover.CompilationInputChecks

