import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromQuantum
import FormalRV.QParamSpecPPM.ClosedProductionGeneralSpec

/-! Compiler correctness for the saved depth-one QROM invocation. The quantum theorem is
obtained from the generic compiler certificate, including measured cleanup and its frame.
Source-spec transport assumes the source theorem and explicit input/locality/budget checks;
it does not assume a target quantum theorem. Inherited source error is retained. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open ClosedQromData

-- The certificate is already constructed and checked. Keep its implementation sealed
-- during theorem application; kernel checks can still inspect its definition.
attribute [local irreducible] generated draft

theorem compiler_error (dim W : Nat) (ae : ArrEnv) :
    ((generated dim W ae).draft.bounds (parameters W)).error = 0 :=
  (generated dim W ae).draft.error_zero (by qppm_kernel_rfl) (parameters W)

theorem compiled_correct (dim W : Nat) (ae : ArrEnv) (hW : 0 < W)
    (hfit : W+4+500*(W+1) < dim) :
    let ctx := context dim W ae
    let g := generated dim W ae
    Circ.toQParamPPMAST source = some g.compiled.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs 32 ctx.ae ctx.dim (parameters W) 0 source S ∧
      ClosedBranchInterpretation.denote ctx.policy [lookup_target] ctx.tf ctx.ae ctx.dim
        ctx.ab ctx.mb ctx.ma (parameters W) target = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo (parameters W))
          (g.draft.hi (parameters W))) actual S J 0 := by
  have h := (generated dim W ae).correct (parameters W) (conditions dim W ae hW hfit)
  simpa only [compiler_error] using h

theorem source_spec (dim W : Nat) (ae : ArrEnv) (hW : 0 < W)
    (hfit : W+4+500*(W+1) < dim)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (spec : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt (context dim W ae).gs 32 ae dim (parameters W) 0 source S →
        SpecErrorResolved.approxSpecTriple spec de fuel c dim S)
    (hi : let ctx := context dim W ae
      let g := generated dim W ae
      GuardErasedSpec.Inputs de fuel c dim spec compiler continuity ctx.D
        (g.draft.guards (parameters W))
        (pool ctx.M (g.draft.lo (parameters W)) (g.draft.hi (parameters W))) 0
        ((g.draft.bounds (parameters W)).junkAmp * ExactChannelBounds.factor
          (resetChain dim (pool ctx.M (g.draft.lo (parameters W))
            (g.draft.hi (parameters W)))))) :
    let ctx := context dim W ae
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt ctx.gs 32 ae dim (parameters W) 0 source S ∧
      ClosedBranchInterpretation.denote ctx.policy [lookup_target] ctx.tf ae dim
        ctx.ab ctx.mb ctx.ma (parameters W) target = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity spec)
        de fuel c dim actual := by
  exact (generated dim W ae).general_source (parameters W) (conditions dim W ae hW hfit)
    de fuel c spec compiler continuity hs (by simpa only [compiler_error] using hi)

#verify_clean compiler_error
#verify_clean compiled_correct
#verify_clean source_spec

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated
