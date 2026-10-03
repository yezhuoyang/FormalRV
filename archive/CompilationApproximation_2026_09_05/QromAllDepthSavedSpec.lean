import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthQuantum
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromParsedSpatial
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumFamily

/-! The actual parsed Lookup quantum row at every recursion depth. Its source theorem is
the only quantum-semantic premise. Compiler correctness, clean inputs, guard invisibility,
and target wire locality are derived from the reusable compiler and scalar placement facts.
The saved source row has no approximation error; approximate rows use SpatialGuardedSpec. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthSavedSpec

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation QromLocalQuantumDrafts ClosedQromData QromParsedSpatial
open RestoredLookupSpecs Junk RegionComposition

theorem saved_quantum (gs : GadgetEnv) (sf tf dim dataEnd D M ab mb d F : Nat)
    (ae : ArrEnv) (env : VarEnv) (p : Parameters) (hd : value p.depth = d)
    (hfound : gs.find lookup_source.name = some lookup_source)
    (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf) (hgeo : Geometry dataEnd D p)
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd)
    (hda : D ≤ ab) (har : ab+sites d (value p.width) ≤ mb)
    (hrm : mb+slots d (value p.width) ≤ M) (hdim : M < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt gs sf ae dim env 0
        (.call lookup_source.name p.args MapExpr.idM) S →
      SpecErrorResolved.approxSpecTriple segmentSource sourceDefs F
        (specContext dim p ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denoteExact [lookup_target] tf ae dim (.lit ab) (.lit mb)
        (.lit M) env (.call lookup_target.name p.args MapExpr.idM) = some actual ∧
      SpecErrorResolved.approxSpecTriple segmentTarget segmentTarget_defs F
        (specContext dim p ae) dim actual := by
  obtain ⟨out,width,hscope,hcert⟩ := QromAllDepthQuantum.constructed d tf p hd htf
  obtain ⟨after,P,S,J,K,L,B,guards,pk,hc,he,hg⟩ := hcert gs sf dim dataEnd D M ab mb ae env
    ⟨.lit 0,[]⟩ hfound hsf rfl rfl hgeo (by simpa only [nexpr_eval,Nat.add_zero] using hda)
    (by simpa only [nexpr_eval,Nat.add_zero] using har)
    (by simpa only [nexpr_eval,Nat.add_zero] using hrm) hdim
  simp only [nexpr_eval,Nat.add_zero] at pk
  obtain ⟨actual,ha,hactual⟩ := ClosedBranchInterpretation.realizes hscope pk.allocated
  have lower : ApproxLowersUpToJunkOn (pool M mb (mb+slots d (value p.width))) actual S J 0 := by
    intro ρ hρ
    rw [hactual]
    exact pk.region.lowering ρ hρ
  have spatial := exact_spatial dim F dataEnd D p ae guards hgeo hpos
    (fun r hr ↦ (hg r hr).1)
  have inputs := ExactSourceSpec.inputs_of_spatial pk.region.record_after pk.region.ordered
    pk.region.record_before pk.region.syndrome_lt spatial
  have target := ExactSourceSpec.spec_of_lowering pk.region lower sourceDefs F
    (specContext dim p ae) segmentSource none (source_proof S pk.source.source) inputs
  refine ⟨actual,ha,?_⟩
  rw [definitions.1,segment_row]
  exact target

/-- Use the original QParam quantum specification directly. Its actual saved error field
is checked to be absent; this bridge cannot silently discard an inherited error. -/
theorem saved_quantum_of_source (gs : GadgetEnv) (sf tf dim dataEnd D M ab mb d F : Nat)
    (ae : ArrEnv) (env : VarEnv) (p : Parameters) (hd : value p.depth = d)
    (hfound : gs.find lookup_source.name = some lookup_source)
    (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf) (hgeo : Geometry dataEnd D p)
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd)
    (hda : D ≤ ab) (har : ab+sites d (value p.width) ≤ mb)
    (hrm : mb+slots d (value p.width) ≤ M) (hdim : M < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt gs sf ae dim env 0
        (.call lookup_source.name p.args MapExpr.idM) S →
      specTriple segmentSource sourceDefs F (specContext dim p ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denoteExact [lookup_target] tf ae dim (.lit ab) (.lit mb)
        (.lit M) env (.call lookup_target.name p.args MapExpr.idM) = some actual ∧
      SpecErrorResolved.approxSpecTriple segmentTarget segmentTarget_defs F
        (specContext dim p ae) dim actual := by
  apply saved_quantum gs sf tf dim dataEnd D M ab mb d F ae env p hd hfound hsf htf hgeo
    hpos hda har hrm hdim
  intro S hs
  have hno : ∀ post, segmentSource.ensures = some post → post.err = none := by
    intro post hp
    have he : post = QromParsedSpatial.post := Option.some.inj
      (hp.symm.trans (show segmentSource.ensures = some QromParsedSpatial.post from rfl))
    rw [he]
    rfl
  exact SpecErrorResolved.spec_of_old
    ((ApproximateSpec.approxSpecTriple_no_error_iff segmentSource sourceDefs F
      (specContext dim p ae) dim S hno).mpr (source_proof S hs))

/-- Every natural recursion depth and output width has an admitted concrete
placement. This specializes the saved-row theorem without asking for any compiler facts. -/
theorem family (d W F : Nat) (ae : ArrEnv) (env : VarEnv)
    (source_proof : ∀ S : BaseCom (QromQuantumFamily.syndrome d W+1),
      PendingCompiler.SourceAt [lookup_source] (16*d+64) ae
        (QromQuantumFamily.syndrome d W+1) env 0
        (.call lookup_source.name (QromQuantumFamily.parameters d W).args MapExpr.idM) S →
      specTriple segmentSource sourceDefs F
        (specContext (QromQuantumFamily.syndrome d W+1) (QromQuantumFamily.parameters d W) ae)
        (QromQuantumFamily.syndrome d W+1) S) :
    ∃ actual : BaseCom (QromQuantumFamily.syndrome d W+1),
      ClosedBranchInterpretation.denoteExact [lookup_target] (95*d+512) ae
        (QromQuantumFamily.syndrome d W+1) (.lit (QromQuantumFamily.dataLimit d W))
        (.lit (QromQuantumFamily.privateStart d W)) (.lit (QromQuantumFamily.syndrome d W)) env
        (.call lookup_target.name (QromQuantumFamily.parameters d W).args MapExpr.idM) =
          some actual ∧
      SpecErrorResolved.approxSpecTriple segmentTarget segmentTarget_defs F
        (specContext (QromQuantumFamily.syndrome d W+1) (QromQuantumFamily.parameters d W) ae)
        (QromQuantumFamily.syndrome d W+1) actual := by
  exact saved_quantum_of_source [lookup_source] (16*d+64) (95*d+512)
    (QromQuantumFamily.syndrome d W+1) (2*d+W+1) (QromQuantumFamily.dataLimit d W)
    (QromQuantumFamily.syndrome d W) (QromQuantumFamily.dataLimit d W)
    (QromQuantumFamily.privateStart d W) d F ae env (QromQuantumFamily.parameters d W)
    rfl rfl le_rfl le_rfl (QromQuantumFamily.geometry d W)
    (by change 2*d+1*W ≤ 2*d+W+1; omega) le_rfl le_rfl le_rfl
    (Nat.lt_succ_self _) source_proof

#verify_clean saved_quantum
#verify_clean saved_quantum_of_source
#verify_clean family

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthSavedSpec
