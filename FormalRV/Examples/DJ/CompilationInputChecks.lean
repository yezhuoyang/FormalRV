import FormalRV.Examples.DJ.ScopedCompilation
import FormalRV.Examples.DJ.ProgramAllocated
import FormalRV.Examples.DJ.SourceSemantic
import FormalRV.Examples.DJ.SpecTargets
import FormalRV.Examples.DJ.CompiledResources
import FormalRV.QParamSpecPPM.Allocator.UniformAllocation

/-! Actual-file declarations, execution inputs, and a missing-frame negative control.
The strict row macro reads all eight obligations from the same canonical DJ artifact. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.DJ.CompilationInputChecks

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.DJ.ScopedArtifact

qppm_compilation_def reviewed from "FormalRV/Examples/DJ/DJ.qppm" for "program"

theorem row_pin : reviewed = SpecTargets.djProgram := rfl
theorem declarations_pin : reviewed_checks = QParamSpecPPM.CompilationChecks.all := rfl
theorem declarations_complete : QParamSpecPPM.CompilationChecks.complete reviewed_checks = true := by decide
theorem outcome_budget_pin : reviewed_outcomeError = none := rfl
theorem same_clauses : SameClauses djCReq reviewed := by constructor <;> rfl

def targetCircuit (AB MB M : Nat) : Option Circ :=
  toCircFresh (.lit AB) (.lit MB) (.lit M) body

/-- Refusal is false here: the guard checks a present circuit and every actual parameter read. -/
def targetScope (AB MB M : Nat) : Bool :=
  match targetCircuit AB MB M with
  | none => false
  | some c => c.wellScoped ["n", "a"] []

theorem source_scope : ScopedCompilation.source.wellScoped ["n", "a"] [] = true := by decide

#verify_clean source_scope

set_option maxHeartbeats 800000 in
theorem target_scope_check (AB MB M : Nat) : targetScope AB MB M = true := by
  simp [targetScope, targetCircuit, toCircFresh, allocCircAt, body,
    prepCirc, measPCirc, measPCircAtWire, frameCirc, wireOf, recOf,
    pauliGate, toZBasis, fromZBasis, zGate, sGate, sdgGate, tdgGate,
    Circ.mzInto, Circ.wellScoped, Circ.freeVars, Circ.arrSyms,
    FormalRV.Symbolic.NExpr.freeVars, FormalRV.Symbolic.NExpr.arrSyms, GPred.freeVars, GPred.arrSyms, mWidth]

#verify_clean target_scope_check

theorem target_scope (AB MB M : Nat) (c : Circ) (hc : targetCircuit AB MB M = some c) :
    c.wellScoped ["n", "a"] [] = true := by
  have h := target_scope_check AB MB M
  simpa only [targetScope, hc] using h

theorem context_and_inputs (dim n a AB MB M : Nat) :
    ApproximateObligation.ContextFor dim (SourceSemantic.runEnv n a) []
      (SourceSemantic.context dim n a) ∧
    ApproximateObligation.circProgramInputsBound (SourceSemantic.runEnv n a) []
      ScopedCompilation.source ∧
    ∀ c, targetCircuit AB MB M = some c →
      ApproximateObligation.circProgramInputsBound (SourceSemantic.runEnv n a) [] c :=
  ⟨SourceSemantic.context_for dim n a, source_scope, target_scope AB MB M⟩

theorem quantum_budget (de : DefEnv) (F dim n a : Nat) (post : Assertion)
    (hp : reviewed.ensures = some post) :
    errorWellFormed de F (SourceSemantic.context dim n a) post ∧
      errorValue de F (SourceSemantic.context dim n a) post = 0 := by
  have hnone : post.err = none := by
    have h : reviewed.ensures.bind Assertion.err = none := rfl
    simpa [hp] using h
  simp [errorWellFormed, errorArraysBound, errorInputsSupplied, errorValue, hnone]

#verify_clean quantum_budget

def readoutWithoutFrame : QParamPPMAST :=
  .forRange "i" (.lit 0) (.var "n")
    (.measP [⟨.var "i", .z, .q⟩] ⟨ProgramAllocated.readoutRecord, .c⟩)

def withoutReadoutFrame : QParamPPMAST :=
  .seqAll ((pieces body).take 19 ++ [readoutWithoutFrame])

/-- Deleting precisely the readout correction cannot pass the actual compiler execution pin. -/
theorem missing_readout_frame_rejected :
    QParamSpecPPM.ScopedCompilation.compiledExecutable ScopedCompilation.sourceGadgets 1024
      (.var "__AB") (.var "__MB") (.var "__M") ScopedCompilation.source ≠
      toCircFresh (.var "__AB") (.var "__MB") (.var "__M")
        (QParamSpecPPM.DJTransport.railNorm withoutReadoutFrame) := by decide

#verify_clean declarations_complete
#verify_clean same_clauses
#verify_clean context_and_inputs
#verify_clean quantum_budget
#verify_clean missing_readout_frame_rejected

end FormalRV.Examples.DJ.CompilationInputChecks
