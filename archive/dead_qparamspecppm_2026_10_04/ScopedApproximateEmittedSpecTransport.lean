import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport
import FormalRV.QParamSpecPPM.SpecErrorSurface

/-!
The reparsed emitted row inherits an already approximate source specification through the
actual scoped compiler. The clean-comparison theorem discharges assertion preservation from
wire bounds; clients do not assume that the resource map preserves arbitrary postconditions.
The written continuity bound includes the explicitly computed comparison-reset amplification.

Source-clause preservation and all eight written check names accompany the quantum theorem.
These syntactic facts do not discharge the separate resource, classical, or outcome columns.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedApproximateEmittedSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- The generated expression is the actual reparsed row's compiler error plus its explicitly
written continuity times the source error, with real-valued continuity checked separately. -/
theorem emitted_error {pc : PCtx} {unit : String} {original : List String}
    (emission : SpecErrorSurface.Emission pc unit original)
    (source target : Assertion)
    (hs : emission.source.block.ensures = some source)
    (ht : emission.target.block.ensures = some target)
    (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreal : (SExpr.evalF de fuel c emission.continuity).im = 0) :
    ApproximateSpec.errorValue de fuel c target =
      (SExpr.evalF de fuel c emission.compilerExpression).re +
        (SExpr.evalF de fuel c emission.continuity).re *
          ApproximateSpec.errorValue de fuel c source :=
  (emission.totalErrorMatches source target hs ht).value de fuel c hreal

/-- Reuse the source approximation to prove the actual emitted quantum row. The witness reset
is confined to the proof; no operation is inserted into the interpreted target program. -/
theorem emitted_spec {pc : PCtx} {unit : String} {original : List String}
    (emission : SpecErrorSurface.Emission pc unit original)
    {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat}
    {src : Circ} {raw scopedAST : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx)
    (gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf raw = some (scopedAST, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi
      src scopedAST Cp Cs J ε K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple emission.source.block de fuel c dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel c dim emission.source.block
      emission.compiler emission.continuity D (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses emission.source.block emission.target.block ∧
      (∀ check : CompilationChecks.Check, check ∈ emission.checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple emission.target.block de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedApproximateSpecTransport.compiled_spec de fuel c
    emission.source.block emission.compiler emission.continuity gadgets tf width compilation
    scoping packet source_proof inputs
  refine ⟨hc, hs, emission.sameClauses, emission.eight_obligations, actual, ht, ?_⟩
  rw [emission.transformation]
  exact hspec

/-- Policy-resolved compilation proves the same reparsed-row conclusion; the supplied packet
already contains the proofs of the local synthesis implementations and their composed error. -/
theorem emitted_spec_resolved {pc : PCtx} {unit : String} {original : List String}
    (emission : SpecErrorSurface.Emission pc unit original)
    {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat}
    {src : Circ} {raw resolved scopedAST : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx)
    (policy : Synthesis.Policy) (rawGadgets gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (library : Synthesis.resolveGadgets policy rawGadgets = some gadgets)
    (resolution : Synthesis.resolve policy raw = some resolved)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf resolved = some (scopedAST, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi
      src scopedAST Cp Cs J ε K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple emission.source.block de fuel c dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel c dim emission.source.block
      emission.compiler emission.continuity D (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses emission.source.block emission.target.block ∧
      (∀ check : CompilationChecks.Check, check ∈ emission.checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple emission.target.block de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedApproximateSpecTransport.compiled_spec_resolved
    de fuel c emission.source.block emission.compiler emission.continuity policy rawGadgets
    gadgets tf width compilation library resolution scoping packet source_proof inputs
  refine ⟨hc, hs, emission.sameClauses, emission.eight_obligations, actual, ht, ?_⟩
  rw [emission.transformation]
  exact hspec

#verify_clean emitted_error
#verify_clean emitted_spec
#verify_clean emitted_spec_resolved

end FormalRV.QParamSpecPPM.ScopedApproximateEmittedSpecTransport
