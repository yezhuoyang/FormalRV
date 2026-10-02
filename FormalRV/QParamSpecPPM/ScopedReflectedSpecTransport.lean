import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.QParamSpecPPM.SpecErrorReflection

/-!
Semantic endpoints for kernel-reviewed reflected rows. The selected source and target ASTs
can be materialized by `qppm_error_reannotation_def`, which has the repository's usual parser
and reflection frontend boundary. Their `Reviewed` recurrence is separately kernel checked.
These theorems derive the target quantum assertion from structural compilation packets, source
specification proofs, wire bounds and explicit error budgets. Complete written names do not
prove the independent classical, outcome or resource columns.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedReflectedSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- Reuse the source approximation to prove the actual emitted quantum row. The witness reset
is confined to the proof; no operation is inserted into the interpreted target program. -/
theorem approximate {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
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
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel c dim source
      (SpecErrorEmission.compilerOption compiler) continuity D (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple target de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedApproximateSpecTransport.compiled_spec de fuel c
    source (SpecErrorEmission.compilerOption compiler) continuity gadgets tf width compilation
    scoping packet source_proof inputs
  refine ⟨hc, hs, reviewed.sameClauses, reviewed.eight_obligations, actual, ht, ?_⟩
  rw [reviewed.transformation]
  exact hspec

/-- Policy-resolved compilation proves the same reparsed-row conclusion; the supplied packet
already contains the proofs of the local synthesis implementations and their composed error. -/
theorem approximate_resolved {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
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
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel c dim source
      (SpecErrorEmission.compilerOption compiler) continuity D (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple target de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedApproximateSpecTransport.compiled_spec_resolved
    de fuel c source (SpecErrorEmission.compilerOption compiler) continuity policy rawGadgets
    gadgets tf width compilation library resolution scoping packet source_proof inputs
  refine ⟨hc, hs, reviewed.sameClauses, reviewed.eight_obligations, actual, ht, ?_⟩
  rw [reviewed.transformation]
  exact hspec

/-- Exact source reuse for the actual reparsed emitted quantum row. Source clauses and all
eight obligation names are retained alongside the semantic conclusion. -/
theorem exact_source {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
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
    (source_proof : specTriple source de fuel c dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel c dim source
      (SpecErrorEmission.compilerOption compiler) D (pool M lo hi) ε) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple target de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedExactSpecTransport.compiled_spec de fuel c
    source (SpecErrorEmission.compilerOption compiler) continuity gadgets tf width compilation
    scoping packet source_proof inputs
  refine ⟨hc, hs, reviewed.sameClauses, reviewed.eight_obligations, actual, ht, ?_⟩
  rw [reviewed.transformation]
  exact hspec

/-- The synthesis-aware endpoint keeps the same parsed-row and source-proof connection.
The synthesis policy's local correctness is supplied through the constructed packet. -/
theorem exact_source_resolved {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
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
    (source_proof : specTriple source de fuel c dim Cs)
    (inputs : ScopedExactSpecTransport.Inputs de fuel c dim source
      (SpecErrorEmission.compilerOption compiler) D (pool M lo hi) ε) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple target de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hspec⟩ := ScopedExactSpecTransport.compiled_spec_resolved de fuel c
    source (SpecErrorEmission.compilerOption compiler) continuity policy rawGadgets gadgets tf
    width compilation library resolution scoping packet source_proof inputs
  refine ⟨hc, hs, reviewed.sameClauses, reviewed.eight_obligations, actual, ht, ?_⟩
  rw [reviewed.transformation]
  exact hspec

#verify_clean approximate
#verify_clean approximate_resolved
#verify_clean exact_source
#verify_clean exact_source_resolved

end FormalRV.QParamSpecPPM.ScopedReflectedSpecTransport
