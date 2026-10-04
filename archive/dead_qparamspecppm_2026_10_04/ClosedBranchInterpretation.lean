import FormalRV.QParamPPM.ClosedBranchScoping
import FormalRV.QParamSpecPPM.SelectedProgramBranches
import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport

/-! The selected-branch adapter uses the existing synthesis policy, allocator and quantum
interpreter. Packets prove the actual output channel and its error; an already approximate
source specification is then transferred by the existing specification theorem. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedBranchInterpretation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ContextualAllocation ScopedProgramComposition Junk
open RegionComposition (pool)

noncomputable def denoteExact (gs : PPMGadgetEnv) (fuel : Nat) (ae : ArrEnv) (dim : Nat)
    (ab mb ma : GExpr) (env : VarEnv) (p : QParamPPMAST) : Option (BaseCom dim) := do
  let (out, _) ← ClosedBranchScoping.inlineCallsScoped gs fuel p
  let c ← toCircFresh ab mb ma out
  c.toBaseCom ae dim env 0

noncomputable def denote (policy : Synthesis.Policy) (rawGs : PPMGadgetEnv)
    (fuel : Nat) (ae : ArrEnv) (dim : Nat) (ab mb ma : GExpr) (env : VarEnv)
    (p : QParamPPMAST) : Option (BaseCom dim) := do
  let gs ← Synthesis.resolveGadgets policy rawGs
  let resolved ← Synthesis.resolve policy p
  denoteExact gs fuel ae dim ab mb ma env resolved

theorem realizes {gs : PPMGadgetEnv} {fuel : Nat} {ae : ArrEnv} {dim : Nat}
    {ab mb ma : GExpr} {env : VarEnv} {p out : QParamPPMAST} {width : GExpr}
    {after : Cursor} {C : BaseCom dim}
    (scoping : ClosedBranchScoping.inlineCallsScoped gs fuel p = some (out, width))
    (allocated : AllocatedAs ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env out C) :
    ∃ actual, denoteExact gs fuel ae dim ab mb ma env p = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval C ρ := by
  obtain ⟨c, actual, ha, hd, he⟩ := allocated
  refine ⟨actual, ?_, he⟩
  change allocCircAt ab mb ma (.lit 0) (.lit 0) [] out =
    some (c, after.base, after.cmap) at ha
  simp [denoteExact, scoping, toCircFresh, ha, hd]

theorem correct {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat}
    {src : Circ} {raw out : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}
    (gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (scoping : ClosedBranchScoping.inlineCallsScoped gadgets tf raw = some (out, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi
      src out Cp Cs J e K L B) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual, denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J e := by
  obtain ⟨actual, hd, he⟩ := realizes scoping packet.allocated
  refine ⟨compilation, packet.source.source, actual, hd, ?_⟩
  intro ρ hρ
  rw [he]
  exact packet.region.lowering ρ hρ

theorem approximate_source {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {ab mb ma : GExpr} {after : Cursor} {D M lo hi : Nat}
    {src : Circ} {raw resolved out : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (policy : Synthesis.Policy) (rawGs gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src = some raw)
    (library : Synthesis.resolveGadgets policy rawGs = some gadgets)
    (resolution : Synthesis.resolve policy raw = some resolved)
    (scoping : ClosedBranchScoping.inlineCallsScoped gadgets tf resolved = some (out, width))
    (packet : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M lo hi
      src out Cp Cs J e K L B)
    (source_proof : SpecErrorResolved.approxSpecTriple source de fuel c dim Cs)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel c dim source compiler continuity
      D (pool M lo hi) e (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    Circ.toQParamPPMAST src = some raw ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 src Cs ∧
      ∃ actual, denote policy rawGs tf ae dim ab mb ma env raw = some actual ∧
        SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
          de fuel c dim actual := by
  obtain ⟨actual, hd, he⟩ := realizes scoping packet.allocated
  have lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J e := by
    intro ρ hρ
    rw [he]
    exact packet.region.lowering ρ hρ
  refine ⟨compilation, packet.source.source, actual, ?_, ?_⟩
  · simp [denote, library, resolution, hd]
  · exact SpecErrorResolved.spec_of_source de fuel c dim source compiler continuity Cs actual
      (fun _ ↦ J ∘ forgetRest dim (pool M lo hi)) source_proof
      (ScopedApproximateSpecTransport.conditions_of_lowering inputs packet.region lower)

#verify_clean realizes
#verify_clean correct
#verify_clean approximate_source

end FormalRV.QParamSpecPPM.ClosedBranchInterpretation
