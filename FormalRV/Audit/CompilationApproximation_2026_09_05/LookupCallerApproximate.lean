import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupWholeProgram

/-! Whole-program transport also retains inherited source approximation. Spatial obligations
are discharged from the parsed root row; real scalar budgets remain explicit obligations. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerApproximate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation LookupCallerData RestoredLookupSpecs
open QromParsedSpatial (specContext values)
open Junk RegionComposition

def sourceWithError (sourceError : Option SExpr) : SpecBlock :=
  SpecErrorEmission.block sourceError (.lit 1) programSource

theorem inherited_error (sourceError : Option SExpr) :
    (sourceWithError sourceError).ensures =
      some { LookupCallerSpatial.post true with err := sourceError } := by
  cases sourceError <;> rfl

theorem target_error (sourceError compiler : Option SExpr) (continuity : SExpr) :
    (SpecErrorEmission.block compiler continuity (sourceWithError sourceError)).ensures =
      some { LookupCallerSpatial.post true with
        err := SpecErrorEmission.combine compiler continuity sourceError } := by
  simp only [SpecErrorEmission.block,inherited_error,Option.map_some,SpecErrorEmission.assertion]

theorem program (sf tf dim dataEnd D M ab mb d F : Nat) (ae : ArrEnv)
    (p : Parameters) (hd : value p.depth = d) (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf)
    (hgeo : Geometry dataEnd D (rootParameters p))
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd) (hda : D ≤ ab)
    (har : ab+sites d (value p.width) ≤ mb) (hrm : mb+slots d (value p.width) ≤ M)
    (hdim : M < dim) :
    ∃ (S actual : BaseCom dim) (B : ℝ),
      PendingCompiler.SourceAt sources (sf+2) ae dim (values (rootParameters p)) 0 root S ∧
      ClosedBranchInterpretation.denoteExact targets (tf+2) ae dim (.lit ab) (.lit mb) (.lit M)
        (values (rootParameters p)) (rootTarget.substEWithAvoid [] p.sigma) = some actual ∧
      ∀ (sourceError compiler : Option SExpr) (continuity : SExpr),
        SpecErrorResolved.approxSpecTriple (sourceWithError sourceError) sourceDefs F
          (specContext dim (rootParameters p) ae) dim S →
        GuardErasedSpec.BudgetInputs sourceDefs F (specContext dim (rootParameters p) ae)
          (sourceWithError sourceError) compiler continuity 0
          (B * ExactChannelBounds.factor (resetChain dim (pool M mb
            (mb+slots d (value p.width))))) →
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity (sourceWithError sourceError))
          sourceDefs F (specContext dim (rootParameters p) ae) dim actual := by
  obtain ⟨out,width,after,P,S,J,K,L,B,guards,ho,pk,hg⟩ := LookupCallerPackets.program
    sf tf dim dataEnd D M ab mb d ae (values (rootParameters p)) p hd hsf htf hgeo hda har hrm hdim
  obtain ⟨actual,ha,hactual⟩ := ClosedBranchInterpretation.realizes ho pk.allocated
  have lower : ApproxLowersUpToJunkOn (pool M mb (mb+slots d (value p.width))) actual S J 0 := by
    intro ρ hρ
    rw [hactual]
    exact pk.region.lowering ρ hρ
  refine ⟨S,actual,B,LookupOriginalSource.execution pk.source.source,ha,?_⟩
  intro sourceError compiler continuity hsource hbudget
  have wires := GuardErasedSpec.wires_of_exact
    (LookupCallerSpatial.exact_spatial true dim F dataEnd D (rootParameters p) ae guards
      hgeo hpos (fun r hr ↦ (hg r hr).1))
  have annotated := GuardErasedSpec.wires_emission wires sourceError (.lit 1)
  exact GuardErasedSpec.spatial_spec_of_lowering pk.region lower sourceDefs F
    (specContext dim (rootParameters p) ae) (sourceWithError sourceError) compiler continuity
    hsource (GuardErasedSpec.spatial_of_parts annotated hbudget)

#verify_clean inherited_error
#verify_clean target_error
#verify_clean program

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerApproximate
