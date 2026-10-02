import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.QParamSpecPPM.SpecErrorSurface

/-!
Connect the scoped compilation proof to the row actually accepted by the emission checker.
The proved source row and the target row are the two parsed rows in `Emission`; its exact
transformation equality turns the generated quantum theorem into a theorem about the emitted
row. The eight check names are present as reviewable obligations. Their presence alone is not
a proof of their resource, classical, or outcome semantics.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedEmittedSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- Exact source reuse for the actual reparsed emitted quantum row. Source clauses and all
eight obligation names are retained alongside the semantic conclusion. -/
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
    (source_proof : specTriple emission.source.block de fuel c dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel c dim emission.source.block
      emission.compiler D (pool M lo hi) ε) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses emission.source.block emission.target.block ∧
      (∀ check : CompilationChecks.Check, check ∈ emission.checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple emission.target.block de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedExactSpecTransport.compiled_spec de fuel c
    emission.source.block emission.compiler emission.continuity gadgets tf width compilation
    scoping packet source_proof inputs
  refine ⟨hc, hs, emission.sameClauses, emission.eight_obligations, actual, ht, ?_⟩
  rw [emission.transformation]
  exact hspec

/-- The synthesis-aware endpoint keeps the same parsed-row and source-proof connection.
The synthesis policy's local correctness is supplied through the constructed packet. -/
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
    (source_proof : specTriple emission.source.block de fuel c dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel c dim emission.source.block
      emission.compiler D (pool M lo hi) ε) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses emission.source.block emission.target.block ∧
      (∀ check : CompilationChecks.Check, check ∈ emission.checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple emission.target.block de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedExactSpecTransport.compiled_spec_resolved de fuel c
    emission.source.block emission.compiler emission.continuity policy rawGadgets gadgets tf
    width compilation library resolution scoping packet source_proof inputs
  refine ⟨hc, hs, emission.sameClauses, emission.eight_obligations, actual, ht, ?_⟩
  rw [emission.transformation]
  exact hspec

#verify_clean emitted_spec
#verify_clean emitted_spec_resolved

end FormalRV.QParamSpecPPM.ScopedEmittedSpecTransport
