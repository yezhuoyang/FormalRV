import FormalRV.QParamSpecPPM.ClosedProductionSemantics
import FormalRV.QParamSpecPPM.AllocatorRecordAdmission

/-! Join quantum compiler correctness and automatic record admission on the same concrete
allocated circuit. Compiler error is retained verbatim. The source-spec endpoint also retains
inherited approximation through the existing checked specification emitter. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ProductionDraft ContextualAllocation RegionComposition Junk

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

structure RecordInputs (g : Generated ctx sf src rawGs saved) (env : VarEnv) (cb : Nat) : Prop where
  layout : AllocatorRecordLayout.check (.add ctx.mb (.lit 0)) g.target.out = true
  publicSSA : SSAReservation.conditions .c env ctx.ae cb g.target.out
  publicBound : cb + (SSAReservation.width .c g.target.out).eval env ctx.ae ≤ ctx.mb.eval env ctx.ae
  privateBound : ctx.mb.eval env ctx.ae + (mWidth g.target.out).eval env ctx.ae ≤ ctx.M

theorem Generated.correct_with_records (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (cb : Nat) (hr : RecordInputs g env cb) :
    ∃ S actual : BaseCom ctx.dim, ∃ c : Circ,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some c ∧
      c.toBaseCom ctx.ae ctx.dim env 0 = some actual ∧
      (CircuitRecordSSA.writes env ctx.ae c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes env ctx.ae c, r < ctx.M) ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨P, S, J, packet⟩ := g.draft.produced env h
  rw [g.output_eq] at packet
  obtain ⟨c, actual, ha, hd, he⟩ := packet.allocated
  have haf : allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) (.lit 0) [] g.target.out =
      some (c,g.draft.after.base,g.draft.after.cmap) := ha
  have hs := AllocatorRecordAdmission.admitted ctx.ab ctx.mb ctx.ma g.target.out c
    g.draft.after.base g.draft.after.cmap env ctx.ae cb ctx.M haf hr.layout
    hr.publicSSA hr.publicBound hr.privateBound
  have hcf : toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some c := by
    simp [toCircFresh, haf]
  refine ⟨S, actual, c, packet.source.source, ?_, hcf, hd, hs.1, hs.2, J, ?_⟩
  · simp [ClosedBranchInterpretation.denote, ClosedBranchInterpretation.denoteExact,
      g.target.library, g.target.resolution, g.target.scoping, hcf, hd]
  · intro ρ hρ
    rw [he]
    exact packet.region.lowering ρ hρ

theorem Generated.approximate_source_with_records (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (cb : Nat) (hr : RecordInputs g env cb)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp) :
    ∃ S actual : BaseCom ctx.dim, ∃ c : Circ,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some c ∧
      c.toBaseCom ctx.ae ctx.dim env 0 = some actual ∧
      (CircuitRecordSSA.writes env ctx.ae c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes env ctx.ae c, r < ctx.M) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨S, actual, c, hsrc, hden, hc, hd, hssa, hcap, _⟩ :=
    g.correct_with_records env h cb hr
  obtain ⟨S', actual', _, hden', hspec⟩ :=
    g.approximate_source env h de F sc source compiler continuity hs hi
  have he : actual' = actual := Option.some.inj (hden'.symm.trans hden)
  subst actual'
  exact ⟨S, actual, c, hsrc, hden, hc, hd, hssa, hcap, hspec⟩

#verify_clean Generated.correct_with_records
#verify_clean Generated.approximate_source_with_records

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
