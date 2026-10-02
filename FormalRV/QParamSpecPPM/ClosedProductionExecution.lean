import FormalRV.QParamSpecPPM.ClosedProductionVMAdmission
import FormalRV.QParamSpecPPM.ClosedProductionExactSpec

/-! Reusable execution witness for generated compiler certificates at an explicit public
record origin. Quantum transport and VM admission are attached to the same interpreted
command. Public origins need not be zero; the allocator's private handles still start at zero. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ProductionDraft RegionComposition Junk

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

structure AdmittedExecution (g : Generated ctx sf src rawGs saved) (env : VarEnv)
    (capacity : SSAReservation.Register → Nat) (actual : BaseCom ctx.dim) where
  circuit : Circ
  denotes : ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim
    ctx.ab ctx.mb ctx.ma env saved = some actual
  allocation : ToCirc.toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some circuit
  interpretation : circuit.toBaseCom ctx.ae ctx.dim env 0 = some actual
  records : (CircuitRecordSSA.writes env ctx.ae circuit).Nodup
  physicalCapacity : ∀ r ∈ CircuitRecordSSA.writes env ctx.ae circuit, r < ctx.M
  vm : VMExecution g.target.out env ctx.ae capacity

theorem Generated.admitted_execution (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (cb : Nat) (hr : RecordInputs g env cb)
    (origin capacity : SSAReservation.Register → Nat)
    (hv : AccessCapacity.AdmittedAt g.target.out env ctx.ae origin capacity) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      Nonempty (AdmittedExecution g env capacity actual) ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨S,actual,c,hs,hd,hc,hb,hssa,hcap,hq⟩ := g.correct_with_records env h cb hr
  exact ⟨S,actual,hs,⟨⟨c,hd,hc,hb,hssa,hcap,hv.execution⟩⟩,hq⟩

theorem Generated.admitted_original_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (cb : Nat) (hr : RecordInputs g env cb)
    (origin capacity : SSAReservation.Register → Nat)
    (hv : AccessCapacity.AdmittedAt g.target.out env ctx.ae origin capacity)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock) (compiler : Option SExpr)
    (hno : ∀ post, source.ensures = some post → post.err = none)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specTriple source de F sc ctx.dim S)
    (hi : ExactSourceSpec.SpatialInputs de F sc source compiler ctx.D
      (g.draft.guards env) (g.draft.bounds env).error) :
    ∃ actual : BaseCom ctx.dim, Nonempty (AdmittedExecution g env capacity actual) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler (.lit 1) source)
        de F sc ctx.dim actual := by
  obtain ⟨S,actual,_,hex,_⟩ := g.admitted_execution env h cb hr origin capacity hv
  obtain ⟨S',actual',_,hd,hq⟩ :=
    g.spatial_original_source env h de F sc source compiler hno hs hi
  have same : actual' = actual := Option.some.inj (hd.symm.trans hex.some.denotes)
  subst actual'
  exact ⟨actual,hex,hq⟩

theorem Generated.admitted_approximate_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (cb : Nat) (hr : RecordInputs g env cb)
    (origin capacity : SSAReservation.Register → Nat)
    (hv : AccessCapacity.AdmittedAt g.target.out env ctx.ae origin capacity)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp) :
    ∃ actual : BaseCom ctx.dim, Nonempty (AdmittedExecution g env capacity actual) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨S,actual,c,_,hd,hc,hb,hssa,hcap,hq⟩ :=
    g.approximate_source_with_records env h cb hr de F sc source compiler continuity hs hi
  exact ⟨actual,⟨⟨c,hd,hc,hb,hssa,hcap,hv.execution⟩⟩,hq⟩

#verify_clean Generated.admitted_execution
#verify_clean Generated.admitted_original_source
#verify_clean Generated.admitted_approximate_source

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
