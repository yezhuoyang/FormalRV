import FormalRV.QParamSpecPPM.CitedBackwardPacket
import FormalRV.QParamSpecPPM.CitedPacketCompiler
import FormalRV.QParamSpecPPM.ProductionDraft

/-! Generated conditions for retained calls that preserve earlier private intervals.
A draft produces the stronger packet itself; it never reconstructs backward preservation
from a forward error bound. Descending loops retain the floor and offset invariants. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedBackwardDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.CitedBackwardPacket
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)

structure Draft (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) where
  after : Scope
  records : Cursor
  lo : VarEnv → Nat
  hi : VarEnv → Nat
  bounds : VarEnv → Bounds
  conditions : VarEnv → Prop
  isExact : Bool
  error_zero : isExact = true → ∀ env, (bounds env).error = 0
  produced : ∀ env, conditions env → ∃ P S : BaseCom ctx.dim,
    ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      Packet ctx.gs ctx.pgs sf tf (ctx.cfgAt off) s0 after r0 records ctx.ae ctx.dim env
        (off.eval env ctx.ae) ctx.D (ctx.mb.eval env ctx.ae) ctx.M (lo env) (hi env)
        src target P S J (bounds env)

noncomputable def rz (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off q k : GExpr) : Draft ctx (sf + 1) (tf + 1) s0 r0 off (.Rz q k) .nop where
  after := s0
  records := r0
  lo env := ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
  hi env := ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
  bounds env := ⟨RzTruncationPacket.error (k.eval env ctx.ae), 1, 1, 1⟩
  conditions env := off.eval env ctx.ae + q.eval env ctx.ae < ctx.D ∧
    ctx.D ≤ ctx.mb.eval env ctx.ae ∧
    ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim
  isExact := false
  error_zero h := by cases h
  produced env h := ⟨_, _, id, truncatedRz ctx.gs ctx.pgs sf tf (ctx.cfgAt off) s0 r0
    ctx.ae ctx.dim env ctx.D (ctx.mb.eval env ctx.ae) ctx.M
    (ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae) q k h.1 h.2.1
    (Nat.le_add_right _ _) h.2.2.1 h.2.2.2⟩

def call {ctx sf tf s0 r0 off name g pg args}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : Draft ctx sf tf ⟨s0.next, []⟩ r0 off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next)) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) where
  after := ⟨d.after.next, []⟩
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions env := pg.params = g.params ∧ g.params.length = args.length ∧
    isRev name = false ∧ SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true ∧
    SourceScopedSubstitution.forwardCalls ctx.gs g.body = true ∧
    FormalRV.QParam.depth g.body ≤ sf ∧ d.conditions env
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := d.produced env h.2.2.2.2.2.2
    exact ⟨P, S, J, hp.call sourceLookup targetLookup h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1⟩

noncomputable def forRangeDown {ctx sf tf s0 r0 off src body v hi}
    (layout : DownLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeDown v hi src) (.forRangeDown v hi body) where
  after := layout.after
  records := layout.recordAfter
  lo := start
  hi env := start env + pitch env * hi.eval env ctx.ae
  bounds env := Bounds.down (fun k ↦ d.bounds ((v, k) :: env)) (hi.eval env ctx.ae)
  conditions env := ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ start env ∧
    start env + pitch env * hi.eval env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim ∧
    ∀ k < hi.eval env ctx.ae,
      let inner := (v, k) :: env
      off.eval inner ctx.ae = off.eval env ctx.ae ∧
      ctx.mb.eval inner ctx.ae = ctx.mb.eval env ctx.ae ∧
      d.lo inner = start env + pitch env * k ∧
      d.hi inner = start env + pitch env * (k + 1) ∧ d.conditions inner
  isExact := d.isExact
  error_zero h env := Bounds.down_error_zero _ _ (fun _ ↦ d.error_zero h _)
  produced env h := by
    classical
    let n := hi.eval env ctx.ae
    have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
        ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        Packet ctx.gs ctx.pgs sf tf (ctx.cfgAt off)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter
          ctx.ae ctx.dim ((v, k.val) :: env) (off.eval env ctx.ae) ctx.D
          (ctx.mb.eval env ctx.ae) ctx.M (start env + pitch env * k.val)
          (start env + pitch env * (k.val + 1)) src body P S J
          (d.bounds ((v, k.val) :: env)) := by
      intro k
      obtain ⟨hoff, hfloor, hlo, hhi, hc⟩ := h.2.2.2.2 k.val k.isLt
      obtain ⟨P, S, J, hp⟩ := d.produced _ hc
      rw [ancillas, records, hoff, hfloor, hlo, hhi] at hp
      exact ⟨P, S, J, hp⟩
    choose P S J hp using chosen
    let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
    let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
    let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
    refine ⟨_, _, _, Packet.forRangeDown layout F C I
      (fun k ↦ d.bounds ((v, k) :: env)) h.1 h.2.1 h.2.2.1 h.2.2.2.1 ?_⟩
    intro k hk
    have hk' : k < n := hk
    simpa only [F, C, I, dif_pos hk'] using hp ⟨k, hk'⟩

structure Generated (ctx : Context) (rawGs : PPMGadgetEnv) (sf : Nat) (src : Circ) where
  compiled : CitedCompile.At ctx.policy src
  library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs
  draft : Draft ctx sf ctx.tf ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) src compiled.resolved

theorem Generated.correct {ctx rawGs sf src} (g : Generated ctx rawGs sf src)
    (env : VarEnv) (h : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.compiled.raw = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool ctx.M
          (g.draft.lo env) (g.draft.hi env)) actual S J (g.draft.bounds env).error := by
  obtain ⟨P, S, J, hp⟩ := g.draft.produced env h
  exact CitedPacketDraft.correct g.compiled g.library ⟨P, S, J, hp.forget⟩

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

/-- Reuse a proved exact source clause through the actual generated compiler endpoint. -/
theorem Generated.exact_source {ctx rawGs sf src} (g : Generated ctx rawGs sf src)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (qctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : ∀ S : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
        specTriple source de fuel qctx ctx.dim S)
    (inputs : ScopedExactSpecTransport.Inputs de fuel qctx ctx.dim source compiler ctx.D
      (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.compiled.raw = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de fuel qctx ctx.dim actual := by
  obtain ⟨P, S, J, hp⟩ := g.draft.produced env h
  exact CitedPacketDraft.exact_source g.compiled g.library ⟨P, S, J, hp.forget⟩
    de fuel qctx source compiler continuity sourceProof inputs

/-- Approximate source clauses retain their own allowance and certified amplification. -/
theorem Generated.approximate_source {ctx rawGs sf src} (g : Generated ctx rawGs sf src)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (qctx : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (sourceProof : ∀ S : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
        SpecErrorResolved.approxSpecTriple source de fuel qctx ctx.dim S)
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel qctx ctx.dim source compiler
      continuity ctx.D (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error
      ((g.draft.bounds env).junkAmp * ExactChannelBounds.factor
        (resetChain ctx.dim
          (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))))) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.compiled.raw = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de fuel qctx ctx.dim actual := by
  obtain ⟨P, S, J, hp⟩ := g.draft.produced env h
  exact CitedPacketDraft.approximate_source g.compiled g.library ⟨P, S, J, hp.forget⟩
    de fuel qctx source compiler continuity sourceProof inputs

#verify_clean Generated.exact_source
#verify_clean Generated.approximate_source

#verify_clean rz
#verify_clean call
#verify_clean forRangeDown
#verify_clean Generated.correct

end FormalRV.QParamSpecPPM.CitedBackwardDraft
