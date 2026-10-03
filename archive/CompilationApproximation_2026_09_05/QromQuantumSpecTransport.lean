import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthQuantum
import FormalRV.QParamSpecPPM.GuardErasedSpec

/-! Connect the all-depth recursive quantum compiler theorem to the existing source-spec
error transformation. The generated target row carries compiler error plus continuity times
source error. Only source correctness and the explicit support/input/budget obligations
remain premises; target quantum correctness is derived from the actual saved compilation. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumSpecTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation QromLocalQuantumDrafts ClosedQromData
open Junk RegionComposition

theorem compilation (p : Parameters) :
    Circ.toQParamPPMAST (.call lookup_source.name p.args MapExpr.idM) =
      some (.call lookup_target.name p.args MapExpr.idM) := by qppm_kernel_rfl

theorem compiled_spec (gs : GadgetEnv) (sf tf dim dataEnd D M ab mb d : Nat)
    (ae : ArrEnv) (env : VarEnv) (p : Parameters) (hd : value p.depth = d)
    (hfound : gs.find lookup_source.name = some lookup_source)
    (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf) (hgeo : Geometry dataEnd D p)
    (hda : D ≤ ab) (har : ab+sites d (value p.width) ≤ mb)
    (hrm : mb+slots d (value p.width) ≤ M) (hdim : M < dim) :
    ∃ (S actual : BaseCom dim) (J : DensityMat dim → DensityMat dim)
      (B : ℝ) (guards : List Nat),
      PendingCompiler.SourceAt gs sf ae dim env 0
        (.call lookup_source.name p.args MapExpr.idM) S ∧
      ClosedBranchInterpretation.denoteExact [lookup_target] tf ae dim (.lit ab) (.lit mb)
        (.lit M) env (.call lookup_target.name p.args MapExpr.idM) = some actual ∧
      ApproxLowersUpToJunkOn (pool M mb (mb+slots d (value p.width))) actual S J 0 ∧
      (∀ r ∈ guards, value p.cb ≤ r ∧ r < value p.cb+(2^d-1)) ∧
      ∀ (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
        (compiler : Option SExpr) (continuity : SExpr),
        SpecErrorResolved.approxSpecTriple source de F sc dim S →
        GuardErasedSpec.Inputs de F sc dim source compiler continuity D guards
          (pool M mb (mb+slots d (value p.width))) 0
          (B * ExactChannelBounds.factor (resetChain dim (pool M mb
            (mb+slots d (value p.width))))) →
        SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
          de F sc dim actual := by
  obtain ⟨out,width,hscope,hcert⟩ := QromAllDepthQuantum.constructed d tf p hd htf
  obtain ⟨after,P,S,J,K,L,B,guards,pk,hc,he,hg⟩ := hcert gs sf dim dataEnd D M ab mb ae env
    ⟨.lit 0,[]⟩ hfound hsf rfl rfl hgeo (by simpa only [nexpr_eval, Nat.add_zero] using hda)
    (by simpa only [nexpr_eval, Nat.add_zero] using har)
    (by simpa only [nexpr_eval, Nat.add_zero] using hrm) hdim
  simp only [nexpr_eval, Nat.add_zero] at pk
  obtain ⟨actual,ha,hactual⟩ := ClosedBranchInterpretation.realizes hscope pk.allocated
  have lower : ApproxLowersUpToJunkOn (pool M mb (mb+slots d (value p.width))) actual S J 0 := by
    intro ρ hρ
    rw [hactual]
    exact pk.region.lowering ρ hρ
  refine ⟨S,actual,J,B,guards,pk.source.source,ha,lower,hg,?_⟩
  intro de F sc source compiler continuity hsource hinputs
  exact SpecErrorResolved.spec_of_source de F sc dim source compiler continuity S actual
    (fun _ ↦ J ∘ forgetRest dim (pool M mb (mb+slots d (value p.width)))) hsource
    (GuardErasedSpec.conditions_of_lowering hinputs pk.region lower)

#verify_clean compilation
#verify_clean compiled_spec

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumSpecTransport
