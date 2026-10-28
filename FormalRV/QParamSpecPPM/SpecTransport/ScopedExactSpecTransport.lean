import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition
import FormalRV.QParamSpecPPM.ErrorRows.SpecErrorResolved
import FormalRV.QParamSpecPPM.SpecTransport.PostconditionLocality

/-!
# Exact source specifications at the scoped compiler endpoint

This module reuses an exact source specification at the actual scoped compiler endpoint (`Inputs`,
`conditions_of_lowering`, `compiled_spec`, `compiled_spec_resolved`). The packet derives the compiler
discrepancy and resource locality from its local rules, and the client checks the parsed error
expression, the initial fresh-resource pool and the postcondition wire bounds. No target postcondition,
whole-program channel comparison, additional resource-map Lipschitz bound or semantic
postcondition-preservation premise is required.

This module transfers the quantum specification column. The classical and outcome columns are unchanged
in the emitted syntax and have their separate semantic transfer theorems.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedExactSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateSpec (errorValue)
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open scoped Matrix.Norms.L2Operator

/-- All remaining checks are made under the source's actual parsed binders. The compiler
budget must dominate the error derived by the packet; merely emitting a resource count does
not establish that inequality. Postcondition locality is reduced to interpreted wire bounds. -/
noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (D : Nat) (W : List Nat) (ε : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        post.err = none ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        CleanOn dim W (QParamSpec.Hoare.PreparedState de fuel c' dim pre) ∧
        ε ≤ errorValue de fuel c' { post with err := compiler } ∧
        PostconditionLocality.postWiresBelow de fuel c' D post
    | _, _ => False

/-- Derive the exact-source transport conditions. The actual target may be an allocator's
channel-equivalent representation of the packet target, as in `Packet.correct`. -/
theorem conditions_of_lowering {de : DefEnv} {fuel : Nat} {c : Ctx} {dim D M lo hi : Nat}
    {source : SpecBlock} {compiler : Option SExpr}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    {Cp Cs actual : BaseCom dim}
    (inputs : Inputs de fuel c dim source compiler D (pool M lo hi) ε)
    (region : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε) :
    SpecErrorResolved.exactConditions de fuel c dim source compiler Cs actual (fun _ ↦ J) := by
  unfold Inputs at inputs
  unfold SpecErrorResolved.exactConditions
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' hc
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at hc ⊢
  obtain ⟨hexact, hwf, hclean, hbudget, hwires⟩ := hc
  refine ⟨hexact, hwf, (lower _ hclean).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right hbudget (norm_nonneg _)
  · exact PostconditionLocality.junkInvisible region de fuel c' _ hwires _ hclean

/-- Transfer the proved source quantum column to the generated target assertion, with the
actual source execution and actual scoped target execution pinned in the conclusion. -/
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
    (source_proof : specTriple source de fuel c dim Cs)
    (inputs : Inputs de fuel c dim source compiler D (pool M lo hi) ε) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hl⟩ := packet.correct gadgets tf width compilation scoping
  exact ⟨hc, hs, actual, ht, SpecErrorResolved.spec_of_exact_source de fuel c dim source
    compiler continuity Cs actual (fun _ ↦ J) source_proof
      (conditions_of_lowering inputs packet.region hl)⟩

/-- Synthesis-aware form. Local implementation certificates generate the packet error; the
explicit budget check relates that error to the expression written in the emitted assertion. -/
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
    (source_proof : specTriple source de fuel c dim Cs)
    (inputs : Inputs de fuel c dim source compiler D (pool M lo hi) ε) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote policy rawGadgets tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity source) de fuel c dim actual := by
  obtain ⟨hc, hs, actual, ht, hl⟩ := packet.correct_resolved policy rawGadgets gadgets tf width
    compilation library resolution scoping
  exact ⟨hc, hs, actual, ht, SpecErrorResolved.spec_of_exact_source de fuel c dim source
    compiler continuity Cs actual (fun _ ↦ J) source_proof
      (conditions_of_lowering inputs packet.region hl)⟩

#verify_clean conditions_of_lowering
#verify_clean compiled_spec
#verify_clean compiled_spec_resolved

end FormalRV.QParamSpecPPM.ScopedExactSpecTransport
