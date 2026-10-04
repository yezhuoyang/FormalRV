import FormalRV.QParamSpecPPM.ScopedGuardedPacket
import FormalRV.QParamSpecPPM.PostconditionLocality
import FormalRV.QParamSpecPPM.SpecErrorResolved
import FormalRV.QParamSpecPPM.SpecErrorReflection

/-! Reuse a proved source specification across approximate retained-control compilation.
Writer postconditions require only support checks: their wires lie in the retained prefix and
avoid classical guards. This covers the data-zero writer postconditions of the Shor audits.
The arbitrary source comparison matrix is transported directly. Its error is multiplied by
the proved resource-map continuity ceiling, then added to the compiler error. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.GuardedRegionComposition FormalRV.QParamSpecPPM.ScopedGuardedPacket
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpecPPM.ApproximateSpec (inputDensity errorValue)
open scoped Matrix.Norms.L2Operator

noncomputable def WriterSupport (de : DefEnv) (fuel : Nat) (c : Ctx) (D : Nat)
    (guards : List Nat) (post : Assertion) : Prop :=
  ∃ writer, Assertion.asWriter post = some writer ∧
    (∀ w ∈ Writer.wires de fuel c writer, w < D) ∧
    (∀ r ∈ guards, r ∉ Writer.wires de fuel c writer)

/-- Postcondition preservation is derived from the child-built resource contract, never
supplied as an enclosing-program quantum obligation. No cleanliness of σ is assumed. -/
theorem assertion_preserved {dim D M lo hi : Nat} {guards : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hs : WriterSupport de fuel c D guards post) (σ : DensityMat dim)
    (hσ : ApproximateSpec.assertionHolds de fuel c dim post σ) :
    ApproximateSpec.assertionHolds de fuel c dim post (J σ) := by
  obtain ⟨writer, hw, hd, hg⟩ := hs
  apply ApproximateSpec.assertionHolds_of_invisible_junk de fuel c dim post J σ hσ
  simp only [ApproximateSpec.junkInvisible, hw]
  apply region.resource_local
  · intro r hr
    apply PostconditionLocality.writer_proj_commutesAt
    intro hm
    have := hd r hm
    omega
  · intro r hr b
    exact (PostconditionLocality.writer_proj_commutesAt de fuel c dim writer r (hg r hr)).proj b

/-- These obligations are syntax/support, fresh-input, and explicit scalar budget checks
under the source's actual parsed binders. Neither target semantics nor target correctness is
an input. `B` is the capsule's generated continuity factor. -/
noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (D : Nat) (guards W : List Nat) (ε B : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := some continuity } ∧
        CleanOn dim W (inputDensity de fuel c' dim pre) ∧
        ε ≤ errorValue de fuel c' { post with err := compiler } ∧
        B ≤ (SExpr.evalF de fuel c' continuity).re ∧
        WriterSupport de fuel c' D guards post
    | _, _ => False

theorem conditions_of_lowering {de : DefEnv} {fuel : Nat} {c : Ctx} {dim D M lo hi : Nat}
    {source : SpecBlock} {compiler : Option SExpr} {continuity : SExpr} {guards : List Nat}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ} {Cp Cs actual : BaseCom dim}
    (inputs : Inputs de fuel c dim source compiler continuity D guards (pool M lo hi) ε B)
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε) :
    SpecErrorResolved.conditions de fuel c dim source compiler continuity Cs actual
      (fun _ ↦ J) := by
  unfold Inputs at inputs
  unfold SpecErrorResolved.conditions
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' hc
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at hc ⊢
  obtain ⟨hw, hL, hclean, he, hB, hs⟩ := hc
  exact ⟨hw, hL,
    (lower _ hclean).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    fun σ τ ↦ (region.junk_lipschitz σ τ).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _)),
    assertion_preserved region de fuel c' _ hs⟩

/-- The actual compiler and scoped interpreter remain pinned. The target quantum row is the
existing automatic error transformation of the proved input row, including inherited error. -/
theorem compiled_spec {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat} {guards : List Nat}
    {src : Circ} {raw scopedAST : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf raw = some (scopedAST, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi guards
      src scopedAST Cp Cs J ε K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : Inputs de fuel c dim source compiler continuity D guards (pool M lo hi) ε B) :
    Circ.toQParamPPMAST src = some raw ∧ PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hl⟩ := packet.correct gadgets tf width compilation scoping
  exact ⟨hc, hs, actual, ht, SpecErrorResolved.spec_of_source de fuel c dim source compiler
    continuity Cs actual (fun _ ↦ J) source_proof (conditions_of_lowering inputs packet.region hl)⟩

/-- Synthesis resolution is pinned independently of local synthesis correctness, which is
already required by the packet. This path permits nonzero compiler error. -/
theorem compiled_spec_resolved {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat} {guards : List Nat}
    {src : Circ} {raw resolved scopedAST : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (policy : Synthesis.Policy) (rawGadgets gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (library : Synthesis.resolveGadgets policy rawGadgets = some gadgets)
    (resolution : Synthesis.resolve policy raw = some resolved)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf resolved = some (scopedAST, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi guards
      src scopedAST Cp Cs J ε K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : Inputs de fuel c dim source compiler continuity D guards (pool M lo hi) ε B) :
    Circ.toQParamPPMAST src = some raw ∧ PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨actual, ht, he⟩ :=
    (ScopedInterpretation.Realizes.of_allocated resolution scoping packet.allocated).denote library
  have hl : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε := by
    intro ρ hρ
    rw [he]
    exact packet.region.lowering ρ hρ
  exact ⟨compilation, packet.source.source, actual, ht,
    SpecErrorResolved.spec_of_source de fuel c dim source compiler continuity Cs actual
      (fun _ ↦ J) source_proof (conditions_of_lowering inputs packet.region hl)⟩

/-- A reparsed, kernel-reviewed row uses the same theorem. Written check names and preserved
clauses are checked here; the independent outcome/classical/resource columns are not inferred. -/
theorem reviewed_spec {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
    {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat} {guards : List Nat}
    {src : Circ} {raw scopedAST : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx) (gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf raw = some (scopedAST, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi guards
      src scopedAST Cp Cs J ε K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : Inputs de fuel c dim source (SpecErrorEmission.compilerOption compiler)
      continuity D guards (pool M lo hi) ε B) :
    ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple target de fuel c dim actual := by
  obtain ⟨_, _, actual, ht, hs⟩ := compiled_spec de fuel c source
    (SpecErrorEmission.compilerOption compiler) continuity gadgets tf width compilation scoping
    packet source_proof inputs
  exact ⟨reviewed.sameClauses, reviewed.eight_obligations, actual, ht,
    reviewed.transformation ▸ hs⟩

#verify_clean assertion_preserved
#verify_clean conditions_of_lowering
#verify_clean compiled_spec
#verify_clean compiled_spec_resolved
#verify_clean reviewed_spec

end FormalRV.QParamSpecPPM.GuardedSpecTransport
