import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumSpecTransport
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromParsedSpatial

/-! Approximate source rows with the actual Lookup binders and quantum assertions reuse
the parsed spatial proof. Only a proved source approximation and explicit scalar budgets
remain. The target error is generated, including the inherited source error. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthApproxSpec

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry QromAllDepthScoping
open QromAllDepthAllocation ClosedQromData QromParsedSpatial RestoredLookupSpecs
open Junk RegionComposition

/-- Reannotate the actual parsed source row; its original quantum postcondition is exact. -/
def sourceWithError (sourceError : Option SExpr) : SpecBlock :=
  SpecErrorEmission.block sourceError (.lit 1) segmentSource

theorem inherited_error (sourceError : Option SExpr) :
    (sourceWithError sourceError).ensures = some { post with err := sourceError } := by
  cases sourceError <;> rfl

theorem target_error (sourceError compiler : Option SExpr) (continuity : SExpr) :
    (SpecErrorEmission.block compiler continuity (sourceWithError sourceError)).ensures =
      some { post with err := SpecErrorEmission.combine compiler continuity sourceError } := by
  simp only [SpecErrorEmission.block,inherited_error,Option.map_some,SpecErrorEmission.assertion]

theorem compiled (gs : GadgetEnv) (sf tf dim dataEnd D M ab mb d F : Nat)
    (ae : ArrEnv) (env : VarEnv) (p : Parameters) (hd : value p.depth = d)
    (hfound : gs.find lookup_source.name = some lookup_source)
    (hsf : 16*d+64 ≤ sf) (htf : 95*d+512 ≤ tf) (hgeo : Geometry dataEnd D p)
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd)
    (hda : D ≤ ab) (har : ab+sites d (value p.width) ≤ mb)
    (hrm : mb+slots d (value p.width) ≤ M) (hdim : M < dim) :
    ∃ (S actual : BaseCom dim) (B : ℝ),
      PendingCompiler.SourceAt gs sf ae dim env 0
        (.call lookup_source.name p.args MapExpr.idM) S ∧
      ClosedBranchInterpretation.denoteExact [lookup_target] tf ae dim (.lit ab) (.lit mb)
        (.lit M) env (.call lookup_target.name p.args MapExpr.idM) = some actual ∧
      ∀ (sourceError compiler : Option SExpr) (continuity : SExpr),
        SpecErrorResolved.approxSpecTriple (sourceWithError sourceError) sourceDefs F
          (specContext dim p ae) dim S →
        GuardErasedSpec.BudgetInputs sourceDefs F (specContext dim p ae)
          (sourceWithError sourceError) compiler continuity 0
          (B * ExactChannelBounds.factor (resetChain dim (pool M mb
            (mb+slots d (value p.width))))) →
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block compiler continuity (sourceWithError sourceError))
          sourceDefs F (specContext dim p ae) dim actual := by
  obtain ⟨S,actual,J,B,guards,hs,ha,hl,hg,transport⟩ := QromQuantumSpecTransport.compiled_spec
    gs sf tf dim dataEnd D M ab mb d ae env p hd hfound hsf htf hgeo hda har hrm hdim
  refine ⟨S,actual,B,hs,ha,?_⟩
  intro sourceError compiler continuity hsource hbudget
  have wires := GuardErasedSpec.wires_of_exact
    (exact_spatial dim F dataEnd D p ae guards hgeo hpos (fun r hr ↦ (hg r hr).1))
  have annotated := GuardErasedSpec.wires_emission wires sourceError (.lit 1)
  have spatial := GuardErasedSpec.spatial_of_parts annotated hbudget
  exact transport sourceDefs F (specContext dim p ae) (sourceWithError sourceError)
    compiler continuity hsource (GuardErasedSpec.inputs_of_spatial (by omega)
      (Nat.le_add_right _ _) hrm hdim spatial)

#verify_clean inherited_error
#verify_clean target_error
#verify_clean compiled

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthApproxSpec
