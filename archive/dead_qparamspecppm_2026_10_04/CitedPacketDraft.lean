import FormalRV.QParamSpecPPM.CitedCallDraft

/-! Packet-backed assembly reuses checked drafts without changing their admission rules. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation CitedCallSemantics
open ScopedProductionCore (Bounds)
open ProductionDraft (Context)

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
      CitedCallPacket.Packet ctx.gs ctx.pgs sf tf (ctx.cfgAt off) s0 after r0 records
        ctx.ae ctx.dim env (off.eval env ctx.ae) ctx.D ctx.M (lo env) (hi env)
        src target P S J (bounds env)

def ofDraft {ctx sf tf s0 r0 off src target}
    (d : CitedCallDraft.Draft ctx sf tf s0 r0 off src target) :
    Draft ctx sf tf s0 r0 off src target where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := CitedCallProducer.produce (d.checked env h)

def seq {ctx sf tf s0 r0 off a b ta tb}
    (x : Draft ctx sf tf s0 r0 off a ta)
    (y : Draft ctx sf tf x.after x.records off b tb) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off (.seq a b) (.app ta tb) where
  after := y.after
  records := y.records
  lo := x.lo
  hi := y.hi
  bounds env := (x.bounds env).seq (y.bounds env)
  conditions env := x.conditions env ∧ y.conditions env ∧ x.hi env = y.lo env
  isExact := x.isExact && y.isExact
  error_zero h env := by
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    exact Bounds.seq_error_zero _ _ (x.error_zero hx env) (y.error_zero hy env)
  produced env h := by
    obtain ⟨P1, S1, J1, px⟩ := x.produced env h.1
    obtain ⟨P2, S2, J2, py⟩ := y.produced env h.2.1
    rw [h.2.2] at px
    exact ⟨_, _, _, px.seq py⟩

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
    exact ⟨_, _, _, hp.call sourceLookup targetLookup h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1⟩

def callWithBodies {ctx sf tf s0 r0 off name g pg args src target}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : Draft ctx sf tf ⟨s0.next, []⟩ r0 off src target)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) := by
  subst src
  subst target
  exact call sourceLookup targetLookup d

#verify_clean ofDraft
#verify_clean seq
#verify_clean call
#verify_clean callWithBodies

end FormalRV.QParamSpecPPM.CitedPacketDraft
