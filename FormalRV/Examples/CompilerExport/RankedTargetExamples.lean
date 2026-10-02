import FormalRV.Compile.RankedTargetConstruction
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.RecursiveLoopFixture
import FormalRV.Examples.CompilerExport.LookupTargetFixture

/-! Recursive target decoding for actual native exports, uniformly in every depth and caller
frame. Negative controls exercise missing guards, nondecreasing calls and rank shadowing.
Successful decoding remains separate from source-history and quantum-correctness obligations. -/
namespace FormalRV.CompilerExportTests.RankedTargetExamples

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace RecursiveLoop

def candidate := RankedTargetConstruction.generate RecursiveLoopFixture.target.gadgets
  "walk" "d" [] "Surface" "LogicData" 128

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem body_decodes (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand RecursiveLoopFixture.target.gadgets budget
      (RankedTargetConstruction.value ctx "d") ctx certificate.signature.gadget.gbody.spine =
        .ok tree :=
  let produced := certificate.body _ ctx (Nat.le_refl _) data logical
  ⟨produced.budget, produced.tree, produced.expands⟩

theorem program_decodes (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand RecursiveLoopFixture.target.gadgets budget
      (ctx.environment.eval (.var "n") + 1) ctx RecursiveLoopFixture.target.body.spine = .ok tree :=
  certificate.call_decodes ctx (.var "n") [] ⟨.lit 0, .lit 0, .lit 0, .lit 0, .lit 0⟩
    rfl data logical

#verify_clean accepted
#verify_clean body_decodes
#verify_clean program_decodes

end RecursiveLoop

namespace Lookup

artifact_string_def freshSource from "FormalRV/Examples/Lookup/Lookup.qppm"
artifact_string_def freshQec from "FormalRV/Examples/CompilerExport/LookupTargetFixture.qec"

theorem source_fresh : some freshSource = LookupTargetFixture.sourceText := rfl

theorem qec_fresh : freshQec = LookupTargetFixture.qecText := rfl

def parameters := ["W", "addrBase", "ancBase", "posBase", "posStride", "segLen", "segStride",
  "ctlW", "base", "tOff", "cb"]

def candidate := RankedTargetConstruction.generate LookupTargetFixture.target.gadgets
  "unaryQROMSegCoh" "d" parameters "Surface" "LogicData" 512

theorem accepted : candidate.isSome = true := by decide +kernel

def certificate := candidate.get accepted

theorem body_decodes (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand LookupTargetFixture.target.gadgets budget
      (RankedTargetConstruction.value ctx "d") ctx certificate.signature.gadget.gbody.spine =
        .ok tree :=
  let produced := certificate.body _ ctx (Nat.le_refl _) data logical
  ⟨produced.budget, produced.tree, produced.expands⟩

theorem call_decodes (ctx : TargetExecution.Context) (first : IdxExpr) (args : List IdxExpr)
    (bases : CallConvention.Bases) (arity : parameters.length = args.length)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand LookupTargetFixture.target.gadgets budget
      (ctx.environment.eval first + 1) ctx [.call "unaryQROMSegCoh"
        (CallConvention.actuals (first :: args) bases "LogicData" "LogicalAncilla")] = .ok tree :=
  certificate.call_decodes ctx first args bases arity data logical

def wrapperParams := ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "ctlW",
  "base", "tOff", "cb"]
def wrapperCandidate := DeclaredCallSignature.generate LookupTargetFixture.target.gadgets
  "unaryQROMCoh" wrapperParams "Surface" "LogicData"
theorem wrapper_accepted : wrapperCandidate.isSome = true := by decide +kernel
def wrapper := wrapperCandidate.get wrapper_accepted

noncomputable def wrapper_body (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    TargetBodyProduction.Result LookupTargetFixture.target.gadgets
      (ctx.environment.eval (.var "d") + 1) ctx wrapper.gadget.gbody.spine :=
  certificate.call ctx (.var "d") [.var "W", .var "addrBase", .var "ancBase", .var "posBase",
    .var "posStride", .var "W", .lit 0, .var "ctlW", .var "base", .var "tOff", .var "cb"]
    ⟨.var "rv_database", .lit 0, .lit 0, .lit 0, .lit 0⟩ rfl data logical

theorem program_decodes (ctx : TargetExecution.Context)
    (data : ctx.environment.dataFamily = "LogicData")
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand LookupTargetFixture.target.gadgets budget
      (ctx.environment.eval (.var "d") + 2) ctx LookupTargetFixture.target.body.spine =
        .ok tree := by
  let args : List IdxExpr := [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase",
    .var "posStride", .var "ctlW", .lit 0, .lit 0, .add (.var "ctlW") (.lit 1)]
  let bases : CallConvention.Bases := ⟨.lit 0, .lit 0, .lit 0, .lit 0, .lit 0⟩
  have resolved := CallConvention.resolved LookupTargetFixture.target.gadgets ctx "unaryQROMCoh"
    wrapper.gadget wrapperParams args bases "Surface" wrapper.dataWidth wrapper.logicalWidth
    wrapper.found (by simpa only [data, logical] using wrapper.shape) rfl
  rw [data, logical] at resolved
  let inside := CallConvention.enter ctx wrapperParams args bases
  let called := TargetBodyProduction.call resolved (wrapper_body inside data logical)
  let produced := TargetBodyProduction.primitive
    (.frame [⟨"LogicData", .var "ctlW", .lit 0, .x, 0⟩]) called
  exact ⟨produced.budget, produced.tree, produced.expands⟩

#verify_clean source_fresh
#verify_clean qec_fresh
#verify_clean accepted
#verify_clean body_decodes
#verify_clean call_decodes
#verify_clean wrapper_accepted
#verify_clean wrapper_body
#verify_clean program_decodes

end Lookup

namespace Negative

def bases : CallConvention.Bases := ⟨.lit 0, .lit 0, .lit 0, .lit 0, .lit 0⟩
def selfCall (arg : IdxExpr) : Prog := .call "walk"
  (CallConvention.actuals [arg] bases "LogicData" "LogicalAncilla")
def check (input : List Prog) := RankedTargetSyntax.generate "walk" "d" "LogicData" 1 64 false input

theorem missing_guard :
    (check [selfCall (.sub (.var "d") (.lit 1))]).isSome = false := by decide +kernel

theorem nondecreasing : (check [.forRange "i" (.lit 0)
    (RankedTargetSyntax.positiveUpper "d") (selfCall (.var "d"))]).isSome = false := by
  decide +kernel

theorem shadowed_rank : (check [.forRange "d" (.lit 0)
    (RankedTargetSyntax.positiveUpper "d") (selfCall (.sub (.var "d") (.lit 1)))]).isSome =
      false := by decide +kernel

theorem runtime_guard : (check [.guard []
    (selfCall (.sub (.var "d") (.lit 1)))]).isSome = false := by decide +kernel

theorem wrong_family : (check [.forRange "i" (.lit 0) (RankedTargetSyntax.positiveUpper "d")
    (.call "walk" (CallConvention.actuals [.sub (.var "d") (.lit 1)] bases
      "OtherData" "LogicalAncilla"))]).isSome = false := by decide +kernel

theorem wrong_arity : (check [.forRange "i" (.lit 0) (RankedTargetSyntax.positiveUpper "d")
    (.call "walk" (CallConvention.actuals [.sub (.var "d") (.lit 1), .lit 7] bases
      "LogicData" "LogicalAncilla"))]).isSome = false := by decide +kernel

#verify_clean missing_guard
#verify_clean nondecreasing
#verify_clean shadowed_rank
#verify_clean runtime_guard
#verify_clean wrong_family
#verify_clean wrong_arity

end Negative

end FormalRV.CompilerExportTests.RankedTargetExamples
