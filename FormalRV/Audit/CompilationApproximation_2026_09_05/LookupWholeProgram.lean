import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSavedCallerSpec
import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupOriginalSource
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumFamily

/-! Whole saved Lookup quantum-spec transfer directly from the original source theorem.
The family endpoint discharges compiler admission for every natural depth and width. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupWholeProgram

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation LookupCallerData RestoredLookupSpecs
open QromParsedSpatial (specContext values)

theorem from_source (sf tf dim dataEnd D M ab mb d F : Nat) (ae : ArrEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (rootParameters p))
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt sources (sf+2) ae dim (values (rootParameters p)) 0 root S →
      specTriple programSource sourceDefs F (specContext dim (rootParameters p) ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denoteExact targets (tf+2) ae dim (.lit ab) (.lit mb) (.lit M)
        (values (rootParameters p)) (rootTarget.substEWithAvoid [] p.sigma) = some actual ∧
      SpecErrorResolved.approxSpecTriple programTarget programTarget_defs F
        (specContext dim (rootParameters p) ae) dim actual := by
  apply LookupSavedCallerSpec.program sf tf dim dataEnd D M ab mb d F ae
    (values (rootParameters p)) p hd hsf htf hgeo hpos hda har hrm hdim
  exact fun S hs ↦ source_proof S (LookupOriginalSource.execution hs)

theorem geometry (d W : Nat) :
    Geometry (2*d+W+1) (QromQuantumFamily.dataLimit d W)
      (rootParameters (QromQuantumFamily.parameters d W)) := by
  have h := QromQuantumFamily.geometry d W
  exact ⟨h.addr_anc,h.anc_ctl,h.anc_pos,h.ctl_bound,h.wire_bound,h.wire_control,
    h.public_start,h.public_end⟩

theorem family (d W F : Nat) (ae : ArrEnv)
    (source_proof : ∀ S : BaseCom (QromQuantumFamily.syndrome d W+1),
      PendingCompiler.SourceAt sources (16*d+66) ae (QromQuantumFamily.syndrome d W+1)
        (values (rootParameters (QromQuantumFamily.parameters d W))) 0 root S →
      specTriple programSource sourceDefs F
        (specContext (QromQuantumFamily.syndrome d W+1)
          (rootParameters (QromQuantumFamily.parameters d W)) ae)
        (QromQuantumFamily.syndrome d W+1) S) :
    ∃ actual : BaseCom (QromQuantumFamily.syndrome d W+1),
      ClosedBranchInterpretation.denoteExact targets (95*d+514) ae
        (QromQuantumFamily.syndrome d W+1) (.lit (QromQuantumFamily.dataLimit d W))
        (.lit (QromQuantumFamily.privateStart d W)) (.lit (QromQuantumFamily.syndrome d W))
        (values (rootParameters (QromQuantumFamily.parameters d W)))
        (rootTarget.substEWithAvoid [] (QromQuantumFamily.parameters d W).sigma) = some actual ∧
      SpecErrorResolved.approxSpecTriple programTarget programTarget_defs F
        (specContext (QromQuantumFamily.syndrome d W+1)
          (rootParameters (QromQuantumFamily.parameters d W)) ae)
        (QromQuantumFamily.syndrome d W+1) actual := by
  exact from_source (16*d+64) (95*d+512) (QromQuantumFamily.syndrome d W+1)
    (2*d+W+1) (QromQuantumFamily.dataLimit d W) (QromQuantumFamily.syndrome d W)
    (QromQuantumFamily.dataLimit d W) (QromQuantumFamily.privateStart d W) d F ae
    (QromQuantumFamily.parameters d W) rfl le_rfl le_rfl (geometry d W)
    (by change 2*d+1*W ≤ 2*d+W+1; omega) le_rfl le_rfl le_rfl
    (Nat.lt_succ_self _) source_proof

#verify_clean from_source
#verify_clean geometry
#verify_clean family

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupWholeProgram
