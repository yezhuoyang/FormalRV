import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition
import FormalRV.QParamSpecPPM.SpecTransport.CleanApproximationWitness
import FormalRV.QParamSpecPPM.ErrorRows.SpecErrorResolved

/-!
# Transfer of approximate source specifications

This module transfers an already approximate source specification mechanically (`Inputs`,
`conditions_of_lowering`, `compiled_spec`, `compiled_spec_resolved`). An arbitrary source comparison
matrix need not have clean private wires: the forgetting map canonicalizes them, preserving the source
postcondition and fixing the actual clean source output, and its explicitly computed amplification is
included in the inherited source-error coefficient. Clients provide wire and scalar budget checks, never a
semantic post-preservation premise. This is a proof-witness construction: no reset is inserted into the
compiled program.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateSpec (errorValue)
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open scoped Matrix.Norms.L2Operator

/-- All arithmetic is checked under the source's parsed binders. `effectiveContinuity` includes
the source-witness reset factor, in addition to the compiler's generated resource-map bound. -/
noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (D : Nat) (W : List Nat) (ε effectiveContinuity : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := some continuity } ∧
        CleanOn dim W (QParamSpec.Hoare.PreparedState de fuel c' dim pre) ∧
        ε ≤ errorValue de fuel c' { post with err := compiler } ∧
        effectiveContinuity ≤ (SExpr.evalF de fuel c' continuity).re ∧
        PostconditionLocality.postWiresBelow de fuel c' D post
    | _, _ => False

theorem conditions_of_lowering {de : DefEnv} {fuel : Nat} {c : Ctx} {dim D M lo hi : Nat}
    {source : SpecBlock} {compiler : Option SExpr} {continuity : SExpr}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    {Cp Cs actual : BaseCom dim}
    (inputs : Inputs de fuel c dim source compiler continuity D (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi))))
    (region : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε) :
    SpecErrorResolved.conditions de fuel c dim source compiler continuity Cs actual
      (fun _ ↦ J ∘ forgetRest dim (pool M lo hi)) := by
  unfold Inputs at inputs
  unfold SpecErrorResolved.conditions
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' hc
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at hc ⊢
  obtain ⟨hw, hL, hclean, he, hB, hwires⟩ := hc
  refine ⟨hw, hL, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, CleanApproximationWitness.reset_fixes dim (pool M lo hi) _
      (region.source_preserves lo hi region.record_after region.record_before _ hclean)]
    exact (lower _ hclean).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  · intro σ τ
    exact (CleanApproximationWitness.packet_reset_lipschitz region σ τ).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  · exact CleanApproximationWitness.packet_assertion_reset region de fuel c' _ hwires

/-- The source approximation is reused directly; its comparison state is cleaned by the
general theorem. The generated bound is compiler error plus written continuity times source
error. Source and actual scoped target execution remain explicit in the result. -/
theorem compiled_spec {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat}
    {src : Circ} {raw scopedAST : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf raw = some (scopedAST, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi
      src scopedAST Cp Cs J ε K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : Inputs de fuel c dim source compiler continuity D (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hl⟩ := packet.correct gadgets tf width compilation scoping
  exact ⟨hc, hs, actual, ht, SpecErrorResolved.spec_of_source de fuel c dim source compiler
    continuity Cs actual (fun _ ↦ J ∘ forgetRest dim (pool M lo hi)) source_proof
      (conditions_of_lowering inputs packet.region hl)⟩

/-- Policy-resolved synthesis uses the same proof-witness construction and explicit bound. -/
theorem compiled_spec_resolved {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat}
    {src : Circ} {raw resolved scopedAST : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (policy : Synthesis.Policy) (rawGadgets gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (library : Synthesis.resolveGadgets policy rawGadgets = some gadgets)
    (resolution : Synthesis.resolve policy raw = some resolved)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf resolved = some (scopedAST, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi
      src scopedAST Cp Cs J ε K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : Inputs de fuel c dim source compiler continuity D (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hl⟩ := packet.correct_resolved policy rawGadgets gadgets tf width
    compilation library resolution scoping
  exact ⟨hc, hs, actual, ht, SpecErrorResolved.spec_of_source de fuel c dim source compiler
    continuity Cs actual (fun _ ↦ J ∘ forgetRest dim (pool M lo hi)) source_proof
      (conditions_of_lowering inputs packet.region hl)⟩

#verify_clean conditions_of_lowering
#verify_clean compiled_spec
#verify_clean compiled_spec_resolved

end FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport
