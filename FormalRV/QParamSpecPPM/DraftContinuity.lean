import FormalRV.QParamSpecPPM.ProductionContinuity
import FormalRV.QParamSpecPPM.GuardedProductionNormalization

/-! Compositional continuity proofs for compiler drafts, preserving the original producer
and its admission conditions. These rules inspect neither a quantum algorithm nor its spec. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.DraftContinuity

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation ProductionContinuity
open ProductionDraft (Context)

def Plain {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : ProductionDraft.Draft ctx sf st (.lit 0) src) (env : VarEnv) (n : Nat) : Prop :=
  d.conditions env → Bounded (d.bounds env) n

def Guarded {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : GuardedProductionDraft.Draft ctx sf st src) (env : VarEnv) (n : Nat) : Prop :=
  d.conditions env → Bounded (d.bounds env) n

theorem run (ctx : Context) (sf : Nat) (st : Cursor) (site : GExpr) (src : Circ)
    (env : VarEnv) : Plain (ProductionDraft.run ctx sf st (.lit 0) site src) env
      (ScopedCheckedRun.merged src).length := ProductionContinuity.run ctx sf st site src env

theorem normalize {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {d : ProductionDraft.Draft ctx sf st (.lit 0) src} {env : VarEnv} {n : Nat}
    (h : Plain d env n) : Plain (ProductionDraft.normalize d) env n := fun hc ↦ h hc.1

theorem associate {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {d : ProductionDraft.Draft ctx sf st (.lit 0) src} {env : VarEnv} {n : Nat}
    (out : QParamPPMAST) (next : GExpr) (shape : AllocatedAssociation.Shape d.out out)
    (h : Plain d env n) : Plain (ProductionDraft.targetAssociation d out next shape) env n := h

theorem plain_seq {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ}
    {x : ProductionDraft.Draft ctx sf st (.lit 0) a} {y : ProductionDraft.Draft ctx sf x.after (.lit 0) b}
    {env : VarEnv} {m n : Nat} (hx : Plain x env m) (hy : Plain y env n) :
    Plain (ProductionDraft.seq x y) env (m+n) :=
  fun h ↦ ProductionContinuity.seq (hx h.1) (hy h.2.1)

theorem of_plain {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {d : ProductionDraft.Draft ctx sf st (.lit 0) src} {env : VarEnv} {n : Nat}
    (h : Plain d env n) : Guarded (GuardedProductionDraft.of_plain d) env n := h

theorem guarded_seq {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ}
    {x : GuardedProductionDraft.Draft ctx sf st a}
    {y : GuardedProductionDraft.Draft ctx sf x.after b}
    {env : VarEnv} {m n : Nat} (hx : Guarded x env m) (hy : Guarded y env n) :
    Guarded (GuardedProductionDraft.seq x y) env (m+n) :=
  fun h ↦ ProductionContinuity.seq (hx h.1) (hy h.2.1)

theorem cif {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {d : GuardedProductionDraft.Draft ctx sf st src} {env : VarEnv} {n : Nat}
    (r : GExpr) (h : Guarded d env n) : Guarded (GuardedProductionDraft.cif r d) env (n+1) :=
  fun hc ↦ ProductionContinuity.conditional (h hc.1)

theorem ite {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ}
    {x : GuardedProductionDraft.Draft ctx sf st a}
    {y : GuardedProductionDraft.Draft ctx sf ⟨x.after.base,st.cmap⟩ b}
    {env : VarEnv} {n : Nat} (g : GPred) (hx : Guarded x env n) (hy : Guarded y env n) :
    Guarded (GuardedProductionDraft.ite g x y) env n := by
  intro h
  change Bounded (if g.eval env ctx.ae then x.bounds env else y.bounds env) n
  split <;> first | exact hx h.1 | exact hy h.2.1

theorem guarded_associate {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {d : GuardedProductionDraft.Draft ctx sf st src} {env : VarEnv} {n : Nat}
    (out : QParamPPMAST) (shape : Nonempty (AllocatedAssociation.Shape d.out out))
    (h : Guarded d env n) : Guarded (GuardedProductionDraft.targetAssociation d out shape) env n :=
  h

theorem guarded_normalize {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {d : GuardedProductionDraft.Draft ctx sf st src} {env : VarEnv} {n : Nat}
    (h : Guarded d env n) : Guarded (GuardedProductionDraft.normalize d) env n :=
  fun hc ↦ h hc.1

theorem adapt {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {d result : GuardedProductionDraft.Draft ctx sf st src} {env : VarEnv} {n : Nat}
    {out : QParamPPMAST} {next : GExpr}
    (he : GuardedProductionDraft.adapt out next d = some result) (h : Guarded d env n) :
    Guarded result env n := by
  unfold GuardedProductionDraft.adapt at he
  split at he
  · contradiction
  · cases he
    exact fun hc ↦ h hc.1

theorem adapt_get {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : GuardedProductionDraft.Draft ctx sf st src) (env : VarEnv) (n : Nat)
    (out : QParamPPMAST) (next : GExpr)
    (hs : (GuardedProductionDraft.adapt out next d).isSome = true) (h : Guarded d env n) :
    Guarded ((GuardedProductionDraft.adapt out next d).get hs) env n :=
  adapt (Option.some_get hs).symm h

theorem forRange {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (v : String) (lo hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : GuardedProductionDraft.Draft ctx sf (ScopedPacketProducer.loopInside st v lo hi out) body)
    (env : VarEnv) (n : Nat)
    (h : ∀ k < hi.eval env ctx.ae-lo.eval env ctx.ae,
      Guarded d ((v,lo.eval env ctx.ae+k)::env) n) :
    Guarded (GuardedProductionDraft.forRange v lo hi out next bodyCirc d) env
      (n*(hi.eval env ctx.ae-lo.eval env ctx.ae)) := by
  intro hc
  exact ProductionContinuity.loop _ _ n (fun k hk ↦ h k hk (hc.2.2.2.2.2.2.1 k hk).1)

#verify_clean run
#verify_clean normalize
#verify_clean associate
#verify_clean plain_seq
#verify_clean of_plain
#verify_clean guarded_seq
#verify_clean cif
#verify_clean ite
#verify_clean guarded_associate
#verify_clean guarded_normalize
#verify_clean adapt
#verify_clean adapt_get
#verify_clean forRange

end FormalRV.QParamSpecPPM.DraftContinuity
