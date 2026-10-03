import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerPackets
import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerSpatial

/-! Apply the compiler packets to the actual saved coherent and root quantum rows.
The authored source quantum theorem is reused directly; target correctness is derived. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSavedCallerSpec

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM ContextualAllocation ScopedGuardedPacket
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation ClosedQromData LookupCallerData RestoredLookupSpecs
open QromParsedSpatial (specContext)
open Junk RegionComposition

def saved (isRoot : Bool) : SpecBlock := if isRoot then programTarget else coherentTarget
def savedDefs (isRoot : Bool) : DefEnv :=
  if isRoot then programTarget_defs else coherentTarget_defs

theorem row_pin (isRoot : Bool) (fuel dim : Nat) (c : Ctx) (C : BaseCom dim) :
    SpecErrorResolved.approxSpecTriple (saved isRoot) (savedDefs isRoot) fuel c dim C ↔
      SpecErrorResolved.approxSpecTriple
        (SpecErrorEmission.block none (.lit 1) (LookupCallerSpatial.source isRoot))
        sourceDefs fuel c dim C := by cases isRoot <;> exact Iff.rfl

theorem of_packet (isRoot : Bool) {sf tf dim dataEnd D M ab mb lo hi F : Nat}
    {ae : ArrEnv} {env : VarEnv} {p : Parameters} {out raw : QParamPPMAST} {width : GExpr}
    {after : Cursor} {P S : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    {K L B : ℝ} {guards : List Nat} {src : Circ}
    (hgeo : Geometry dataEnd D p)
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd)
    (hguards : ∀ r ∈ guards, value p.cb ≤ r)
    (scoping : ClosedBranchScoping.inlineCallsScoped targets tf raw = some (out,width))
    (packet : Packet sources sf ⟨.lit ab,.lit mb,.lit M,.lit 0⟩ ⟨.lit 0,[]⟩ after ae dim env 0
      D M lo hi guards src out P S J 0 K L B)
    (source_proof : specTriple (LookupCallerSpatial.source isRoot) sourceDefs F
      (specContext dim p ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denoteExact targets tf ae dim (.lit ab) (.lit mb) (.lit M)
        env raw = some actual ∧
      SpecErrorResolved.approxSpecTriple (saved isRoot) (savedDefs isRoot) F
        (specContext dim p ae) dim actual := by
  obtain ⟨actual,ha,hactual⟩ := ClosedBranchInterpretation.realizes scoping packet.allocated
  have lower : ApproxLowersUpToJunkOn (pool M lo hi) actual S J 0 := by
    intro ρ hρ
    rw [hactual]
    exact packet.region.lowering ρ hρ
  have hno : ∀ post, (LookupCallerSpatial.source isRoot).ensures = some post →
      post.err = none := by
    intro post hp
    have hpost : (LookupCallerSpatial.source isRoot).ensures =
        some (LookupCallerSpatial.post isRoot) := by cases isRoot <;> rfl
    have he := Option.some.inj (hp.symm.trans hpost)
    rw [he,LookupCallerSpatial.no_error]
  have hs := SpecErrorResolved.spec_of_old
    ((ApproximateSpec.approxSpecTriple_no_error_iff (LookupCallerSpatial.source isRoot)
      sourceDefs F (specContext dim p ae) dim S hno).mpr source_proof)
  have spatial := LookupCallerSpatial.exact_spatial isRoot dim F dataEnd D p ae guards
    hgeo hpos hguards
  have inputs := ExactSourceSpec.inputs_of_spatial packet.region.record_after packet.region.ordered
    packet.region.record_before packet.region.syndrome_lt spatial
  refine ⟨actual,ha,(row_pin isRoot F dim _ _).mpr ?_⟩
  exact ExactSourceSpec.spec_of_lowering packet.region lower sourceDefs F (specContext dim p ae)
    (LookupCallerSpatial.source isRoot) none hs inputs

theorem coherent (sf tf dim dataEnd D M ab mb d F : Nat) (ae : ArrEnv) (env : VarEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (segment p))
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim)
    (source_proof : ∀ S : BaseCom dim, PendingCompiler.SourceAt sources (sf+1) ae dim env 0
      (.call coherent_source.name (args p) MapExpr.idM) S →
      specTriple coherentSource sourceDefs F (specContext dim (segment p) ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denoteExact targets (tf+1) ae dim (.lit ab) (.lit mb) (.lit M)
        env (.call coherent_target.name (args p) MapExpr.idM) = some actual ∧
      SpecErrorResolved.approxSpecTriple coherentTarget coherentTarget_defs F
        (specContext dim (segment p) ae) dim actual := by
  obtain ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg⟩ := LookupCallerPackets.coherent
    sf tf dim dataEnd D M ab mb d ae env p hd hsf htf hgeo hda har hrm hdim
  exact of_packet false (width := width) hgeo hpos (fun r hr ↦ (hg r hr).1)
    (by simp only [ClosedBranchScoping.inlineCallsScoped,ho,Option.map_some]) pk
    (source_proof S pk.source.source)

theorem program (sf tf dim dataEnd D M ab mb d F : Nat) (ae : ArrEnv) (env : VarEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (rootParameters p))
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim)
    (source_proof : ∀ S : BaseCom dim, PendingCompiler.SourceAt sources (sf+2) ae dim env 0
      (root.substE p.sigma) S →
      specTriple programSource sourceDefs F (specContext dim (rootParameters p) ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denoteExact targets (tf+2) ae dim (.lit ab) (.lit mb) (.lit M)
        env (rootTarget.substEWithAvoid [] p.sigma) = some actual ∧
      SpecErrorResolved.approxSpecTriple programTarget programTarget_defs F
        (specContext dim (rootParameters p) ae) dim actual := by
  obtain ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg⟩ := LookupCallerPackets.program
    sf tf dim dataEnd D M ab mb d ae env p hd hsf htf hgeo hda har hrm hdim
  exact of_packet true hgeo hpos (fun r hr ↦ (hg r hr).1) ho pk
    (source_proof S pk.source.source)

#verify_clean row_pin
#verify_clean of_packet
#verify_clean coherent
#verify_clean program

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupSavedCallerSpec
