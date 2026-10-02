import FormalRV.Examples.DJ.CompilationInputChecks
import FormalRV.Examples.DJ.CompiledTheorem

/-! Public interpretation of all eight same-file compilation clauses for DJ's scoped
exact fragment. The fixed meanings use the actual compiler, parser, allocator, input
scope checker and source/target semantics. The shared junk map comes from the closed
local-gate capsule; it cannot be chosen independently for the frame obligation. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.CompilationChecks

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.RegionComposition FormalRV.QParamSpecPPM.Junk
open FormalRV.Examples.DJ.CompilationInputChecks FormalRV.Examples.DJ.SourceSemantic

abbrev Check := QParamSpecPPM.CompilationChecks.Check

def ancBase (n : Nat) : Nat := 2*n+1
def recordBase (n : Nat) : Nat := 11*n+4
def parity (n : Nat) : Nat := 38*n+13
def recordEnd (n : Nat) : Nat := recordBase n+27*n+9
def clean (n : Nat) : List Nat := pool (parity n) (recordBase n) (recordEnd n)
def retained (n : Nat) : List Nat := List.range (2*n+1)

noncomputable def targetModel (dim n a : Nat) : BaseCom dim :=
  ProgramModel.command (runEnv n a) [] dim (ancBase n) (recordBase n) (parity n)

noncomputable def executionPins (dim n a : Nat) : Prop :=
  (FormalRV.QParam.elabAt djGadgets [] 64 (runEnv n a) djProgC).toBaseCom
      [] dim (runEnv n a) 0 = some (model dim n a) ∧
  QParamSpecPPM.ScopedCompilation.compiledExecutable ScopedCompilation.sourceGadgets 1024
      (.var "__AB") (.var "__MB") (.var "__M") ScopedCompilation.source =
    QParamSpecPPM.ScopedCompilation.executable ScopedArtifact.body.file.gadgets 1024
      (.var "__AB") (.var "__MB") (.var "__M") ScopedArtifact.body.file.prog ∧
  ∃ actual : BaseCom dim,
    ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
      (.lit (ancBase n)) (.lit (recordBase n)) (.lit (parity n)) (runEnv n a)
      ScopedArtifact.body.file.prog = some actual ∧
    ∀ ρ, c_eval actual ρ = c_eval (targetModel dim n a) ρ

/-- Each clause has a concrete requirement; no clause is an arbitrary proposition or `True`. -/
noncomputable def meaning (F dim n a : Nat) (J : DensityMat dim → DensityMat dim) : Check → Prop
  | .sourceSpec =>
      specTriple djCReq reviewed_defs F (context dim n a) dim (model dim n a) ∧
      specCregOf djCReq reviewed_defs F (context dim n a) dim (model dim n a) ∧
      specOutcomesOf djCReq reviewed_defs F (context dim n a) dim (model dim n a)
  | .parameterBindings =>
      ApproximateObligation.ContextFor dim (runEnv n a) [] (context dim n a) ∧
      ApproximateObligation.circProgramInputsBound (runEnv n a) [] ScopedCompilation.source ∧
      ∀ c, targetCircuit (ancBase n) (recordBase n) (parity n) = some c →
        ApproximateObligation.circProgramInputsBound (runEnv n a) [] c
  | .executionPins => executionPins dim n a
  | .localCompilation => Capsule dim (2*n+1) (parity n) (recordBase n) (recordEnd n)
      (targetModel dim n a) (model dim n a) J
  | .cleanResources => ∀ pre, reviewed.assumes = some pre →
      CleanOn dim (clean n) (inputDensity reviewed_defs F (context dim n a) dim pre)
  | .localFrame =>
      CheckedCompilation.FrameClosedOn dim (retained n) (clean n) J ∧
      ∀ pre, reviewed.assumes = some pre →
        CleanOn dim (clean n)
          (c_eval (model dim n a) (inputDensity reviewed_defs F (context dim n a) dim pre))
  | .errorBudget => reviewed_outcomeError = none ∧
      ∀ post, reviewed.ensures = some post →
        errorWellFormed reviewed_defs F (context dim n a) post ∧
        errorValue reviewed_defs F (context dim n a) post = 0
  | .preservedClauses => SameClauses djCReq reviewed ∧
      ResourceColumn.Correct CompiledResources.column ScopedArtifact.body
        ScopedArtifact.body.ancWidth ScopedArtifact.body.file.cwidth

noncomputable def Verified (F dim n a : Nat) : Prop :=
  ∃ J : DensityMat dim → DensityMat dim,
    QParamSpecPPM.CompilationChecks.Satisfies (meaning F dim n a J) reviewed_checks

theorem execution_pins (dim n a : Nat) : executionPins dim n a := by
  refine ⟨source_pin dim n a, ScopedCompilation.executable_pin, ?_⟩
  obtain ⟨actual, hd, he⟩ := ProgramAllocated.denotes (runEnv n a) [] dim
    (ancBase n) (recordBase n) (parity n)
  exact ⟨actual, hd, fun ρ => (he ρ).trans
    (ProgramModel.channel (runEnv n a) [] dim (ancBase n) (recordBase n) (parity n) ρ)⟩

theorem verified (F dim n a : Nat) (hn : 0<n) (hfit : 38*n+14≤dim) : Verified F dim n a := by
  obtain ⟨J, hc⟩ := ProgramCertificate.closed dim n a (ancBase n) (recordBase n) (parity n)
    hn (by simp [ancBase]) (by dsimp [ancBase, recordBase]; omega)
    (by dsimp [recordBase, parity]; omega) (by dsimp [parity]; omega)
  have hcols : Capsule dim (2*n+1) (parity n) (recordBase n) (recordEnd n)
      (targetModel dim n a) (model dim n a) J := hc
  have hW := pool_bounds dim (parity n) (recordBase n) (recordEnd n)
    hcols.record_before hcols.syndrome_lt
  have hinput : ∀ pre, reviewed.assumes = some pre →
      CleanOn dim (clean n) (inputDensity reviewed_defs F (context dim n a) dim pre) := by
    intro pre hp
    apply clean_input reviewed_defs F dim n a pre (same_clauses.assumes.trans hp) _ hW
  refine ⟨J, declarations_complete, ?_⟩
  intro k _
  cases k with
  | sourceSpec =>
      exact ⟨quantum_spec reviewed_defs F dim n a hn (by omega),
        classical_spec reviewed_defs F dim n a,
        outcome_spec reviewed_defs F dim n a hn (by omega)⟩
  | parameterBindings => exact context_and_inputs dim n a (ancBase n) (recordBase n) (parity n)
  | executionPins => exact execution_pins dim n a
  | localCompilation => exact hcols
  | cleanResources => exact hinput
  | localFrame =>
      refine ⟨hcols.frame _ (fun w hw => List.mem_range.mp hw), ?_⟩
      intro pre hp
      exact hcols.source_preserves _ _ hcols.record_after hcols.record_before _ (hinput pre hp)
  | errorBudget => exact ⟨outcome_budget_pin, quantum_budget reviewed_defs F dim n a⟩
  | preservedClauses => exact ⟨same_clauses, CompiledResources.complete_resource_column⟩

/-- Public conclusion: successful actual-file execution, the complete parsed state clause,
the parsed exact outcome clause, and the independently proved complete resource column. -/
theorem Verified.sound {F dim n a : Nat} (h : Verified F dim n a) (hn : 0<n) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
        (.lit (ancBase n)) (.lit (recordBase n)) (.lit (parity n)) (runEnv n a)
        ScopedArtifact.body.file.prog = some actual ∧
      ClassicalTransfer.approxFullTriple reviewed reviewed_defs F (context dim n a) dim actual ∧
      approxSpecOutcomesOf reviewed reviewed_outcomeError reviewed_defs F
        (context dim n a) dim actual ∧
      ResourceColumn.Correct CompiledResources.column ScopedArtifact.body
        ScopedArtifact.body.ancWidth ScopedArtifact.body.file.cwidth := by
  obtain ⟨J, h⟩ := h
  have hc : Capsule dim (2*n+1) (parity n) (recordBase n) (recordEnd n)
      (targetModel dim n a) (model dim n a) J := h.get .localCompilation
  obtain ⟨_, _, actual, hd, he⟩ := h.get .executionPins
  have ha := hc.congr he (fun _ => rfl) hc.source_fresh
  refine ⟨actual, hd, ?_, ?_, (h.get .preservedClauses).2⟩
  · rw [row_pin]
    exact CompiledSpec.full_of_capsule reviewed_defs F dim n a (parity n)
      (recordBase n) (recordEnd n) hn actual J ha
  · rw [row_pin, outcome_budget_pin]
    exact CompiledSpec.outcomes_of_capsule reviewed_defs F dim n a (parity n)
      (recordBase n) (recordEnd n) hn actual J ha

#verify_clean execution_pins
#verify_clean verified
#verify_clean Verified.sound

end FormalRV.Examples.DJ.CompilationChecks
