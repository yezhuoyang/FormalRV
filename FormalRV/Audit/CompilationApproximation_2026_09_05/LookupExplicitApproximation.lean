import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupBoundedPackets
import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitBudget

/-! Whole-program approximate source transport with every continuity-budget obligation
discharged. The output error is the explicit expression times the inherited source error. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation LookupCallerData RestoredLookupSpecs
open QromParsedSpatial (specContext values)
open Junk RegionComposition LookupCallerApproximate

theorem program (sf tf dim dataEnd D M ab mb d F : Nat) (ae : ArrEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (rootParameters p))
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim) :
    ∃ (S actual : BaseCom dim),
      PendingCompiler.SourceAt sources (sf+2) ae dim (values (rootParameters p)) 0 root S ∧
      ClosedBranchInterpretation.denoteExact targets (tf+2) ae dim (.lit ab) (.lit mb) (.lit M)
        (values (rootParameters p)) (rootTarget.substEWithAvoid [] p.sigma) = some actual ∧
      ∀ (sourceError : Option SExpr),
        SpecErrorResolved.approxSpecTriple (sourceWithError sourceError) sourceDefs F
          (specContext dim (rootParameters p) ae) dim S →
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block none LookupContinuityExpression.continuity
            (sourceWithError sourceError))
          sourceDefs F (specContext dim (rootParameters p) ae) dim actual := by
  obtain ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg,hB⟩ := LookupBoundedPackets.program
    sf tf dim dataEnd D M ab mb d ae (values (rootParameters p)) p hd hsf htf hgeo hda har hrm hdim
  obtain ⟨actual,ha,hactual⟩ := ClosedBranchInterpretation.realizes ho pk.allocated
  have lower : ApproxLowersUpToJunkOn (pool M mb (mb+slots d (value p.width))) actual S J 0 := by
    intro ρ hρ
    rw [hactual]
    exact pk.region.lowering ρ hρ
  refine ⟨S,actual,LookupOriginalSource.execution pk.source.source,ha,?_⟩
  intro sourceError hsource
  have hbudget := LookupExplicitBudget.caller dim M mb F d ae (rootParameters p) hd
    B hB hrm hdim sourceError
  have wires := GuardErasedSpec.wires_of_exact
    (LookupCallerSpatial.exact_spatial true dim F dataEnd D (rootParameters p) ae guards
      hgeo hpos (fun r hr ↦ (hg r hr).1))
  have annotated := GuardErasedSpec.wires_emission wires sourceError (.lit 1)
  exact GuardErasedSpec.spatial_spec_of_lowering pk.region lower sourceDefs F
    (specContext dim (rootParameters p) ae) (sourceWithError sourceError) none
    LookupContinuityExpression.continuity
    hsource (GuardErasedSpec.spatial_of_parts annotated hbudget)


theorem from_source (sf tf dim dataEnd D M ab mb d F : Nat) (ae : ArrEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (rootParameters p))
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim)
    (sourceError : Option SExpr)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt sources (sf+2) ae dim (values (rootParameters p)) 0 root S →
      SpecErrorResolved.approxSpecTriple (sourceWithError sourceError) sourceDefs F
        (specContext dim (rootParameters p) ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denoteExact targets (tf+2) ae dim (.lit ab) (.lit mb) (.lit M)
        (values (rootParameters p)) (rootTarget.substEWithAvoid [] p.sigma) = some actual ∧
      SpecErrorResolved.approxSpecTriple
        (SpecErrorEmission.block none LookupContinuityExpression.continuity
          (sourceWithError sourceError)) sourceDefs F
        (specContext dim (rootParameters p) ae) dim actual := by
  obtain ⟨S,actual,hs,ha,transport⟩ := program sf tf dim dataEnd D M ab mb d F ae p hd
    hsf htf hgeo hpos hda har hrm hdim
  exact ⟨actual,ha,transport sourceError (source_proof S hs)⟩

theorem family (d W F : Nat) (ae : ArrEnv)
    (sourceError : Option SExpr)
    (source_proof : ∀ S : BaseCom (QromQuantumFamily.syndrome d W+1),
      PendingCompiler.SourceAt sources (16*d+66) ae (QromQuantumFamily.syndrome d W+1)
        (values (rootParameters (QromQuantumFamily.parameters d W))) 0 root S →
      SpecErrorResolved.approxSpecTriple (sourceWithError sourceError) sourceDefs F
        (specContext (QromQuantumFamily.syndrome d W+1)
          (rootParameters (QromQuantumFamily.parameters d W)) ae)
        (QromQuantumFamily.syndrome d W+1) S) :
    ∃ actual : BaseCom (QromQuantumFamily.syndrome d W+1),
      ClosedBranchInterpretation.denoteExact targets (95*d+514) ae
        (QromQuantumFamily.syndrome d W+1) (.lit (QromQuantumFamily.dataLimit d W))
        (.lit (QromQuantumFamily.privateStart d W)) (.lit (QromQuantumFamily.syndrome d W))
        (values (rootParameters (QromQuantumFamily.parameters d W)))
        (rootTarget.substEWithAvoid [] (QromQuantumFamily.parameters d W).sigma) = some actual ∧
      SpecErrorResolved.approxSpecTriple
        (SpecErrorEmission.block none LookupContinuityExpression.continuity
          (sourceWithError sourceError)) sourceDefs F
        (specContext (QromQuantumFamily.syndrome d W+1)
          (rootParameters (QromQuantumFamily.parameters d W)) ae)
        (QromQuantumFamily.syndrome d W+1) actual := by
  exact from_source (16*d+64) (95*d+512) (QromQuantumFamily.syndrome d W+1)
    (2*d+W+1) (QromQuantumFamily.dataLimit d W) (QromQuantumFamily.syndrome d W)
    (QromQuantumFamily.dataLimit d W) (QromQuantumFamily.privateStart d W) d F ae
    (QromQuantumFamily.parameters d W) rfl le_rfl le_rfl (LookupWholeProgram.geometry d W)
    (by change 2*d+1*W ≤ 2*d+W+1; omega) le_rfl le_rfl le_rfl
    (Nat.lt_succ_self _) sourceError source_proof

#verify_clean program
#verify_clean from_source
#verify_clean family

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitApproximation
