import FormalRV.QParamSpecPPM.ScopedProgramComposition
import FormalRV.QParamSpecPPM.SpecErrorResolved

/-!
Reuse a proved source specification at the scoped compiler endpoint. The target assertion is
generated, including inherited source error. Compiler discrepancy and resource-map continuity
come from the structural packet; only explicit input/layout, expression-budget, and assertion
locality checks remain under the source's actual binders. There is no target-spec premise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateSpec (inputDensity errorValue assertionHolds)
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open scoped Matrix.Norms.L2Operator

/-- Reviewable boundary checks for the generated specification. These do not contain a
whole-program channel comparison, a target postcondition, or a Lipschitz proof. The last field
is assertion locality for the already generated resource map, including any applied frame. -/
noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (W : List Nat) (J : DensityMat dim → DensityMat dim) (ε B : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := some continuity } ∧
        CleanOn dim W (inputDensity de fuel c' dim pre) ∧
        ε ≤ errorValue de fuel c' { post with err := compiler } ∧
        B ≤ (SExpr.evalF de fuel c' continuity).re ∧
        (∀ σ, assertionHolds de fuel c' dim post σ →
          assertionHolds de fuel c' dim post (J σ))
    | _, _ => False

theorem conditions_of_lowering {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {source : SpecBlock} {compiler : Option SExpr} {continuity : SExpr}
    {W : List Nat} {J : DensityMat dim → DensityMat dim} {ε B : ℝ}
    {Cp Cs : BaseCom dim}
    (h : Inputs de fuel c dim source compiler continuity W J ε B)
    (lower : ApproxLowersUpToJunkOn W Cp Cs J ε)
    (lip : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖) :
    SpecErrorResolved.conditions de fuel c dim source compiler continuity Cs Cp (fun _ ↦ J) := by
  unfold Inputs at h
  unfold SpecErrorResolved.conditions
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ h
  intro c' hc
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at hc ⊢
  obtain ⟨hw, hL, hclean, he, hB, hpost⟩ := hc
  refine ⟨hw, hL, (lower _ hclean).trans ?_, ?_, hpost⟩
  · exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  · intro σ τ
    exact (lip σ τ).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

/-- One application transfers an already approximate source proof to the generated target
specification, using the actual source and scoped target executions from the packet. -/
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
    (inputs : Inputs de fuel c dim source compiler continuity (pool M lo hi) J ε B) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hl⟩ := packet.correct gadgets tf width compilation scoping
  exact ⟨hc, hs, actual, ht, SpecErrorResolved.spec_of_source de fuel c dim source compiler
    continuity Cs actual (fun _ ↦ J) source_proof
      (conditions_of_lowering inputs hl packet.region.junk_lipschitz)⟩

/-- Synthesis-aware form. All local implementations are checked in the packet before its
derived bound is combined with the source proof; resolving syntax alone proves no error claim. -/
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
    (inputs : Inputs de fuel c dim source compiler continuity (pool M lo hi) J ε B) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hl⟩ := packet.correct_resolved policy rawGadgets gadgets tf width
    compilation library resolution scoping
  exact ⟨hc, hs, actual, ht, SpecErrorResolved.spec_of_source de fuel c dim source compiler
    continuity Cs actual (fun _ ↦ J) source_proof
      (conditions_of_lowering inputs hl packet.region.junk_lipschitz)⟩

#verify_clean conditions_of_lowering
#verify_clean compiled_spec
#verify_clean compiled_spec_resolved

end FormalRV.QParamSpecPPM.ScopedSpecTransport
