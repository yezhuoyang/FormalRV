import FormalRV.QParamSpecPPM.GuardedProductionBounds
import FormalRV.QParamSpecPPM.ProductionFrontend

/-! Generated guarded obligations reuse ordinary drafts as leaves. Retained controls and
read-only checks are computed from source syntax; clients prove scalar and address conditions,
without supplying local capsules or target semantic equations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds sourceCommand source_eq)
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedGuardedPacket
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.ClassicalRead

structure Draft (ctx : Context) (sf : Nat) (st : Cursor) (src : Circ) where
  out : QParamPPMAST
  after : Cursor
  next : GExpr
  lo : VarEnv → Nat
  hi : VarEnv → Nat
  bounds : VarEnv → Bounds
  guards : VarEnv → List Nat
  conditions : VarEnv → Prop
  isExact : Bool
  error_zero : isExact = true → ∀ env, (bounds env).error = 0
  produced : ∀ env, conditions env → ∃ P S : BaseCom ctx.dim,
    ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      Packet ctx.gs sf ctx.cfg st after ctx.ae ctx.dim env 0 ctx.D ctx.M
        (lo env) (hi env) (guards env) src out P S J
        (bounds env).error (bounds env).targetAmp (bounds env).idealAmp (bounds env).junkAmp

def of_plain {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : ProductionDraft.Draft ctx sf st (.lit 0) src) : Draft ctx sf st src where
  out := d.out
  after := d.after
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  guards _ := []
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := ProductionDraft.produced d env h
    exact ⟨P, S, J, ScopedGuardedPacket.of_plain hp⟩

noncomputable def seq {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ}
    (x : Draft ctx sf st a) (y : Draft ctx sf x.after b) :
    Draft ctx (sf+1) st (.seq a b) where
  out := .app x.out y.out
  after := y.after
  next := y.next
  lo := x.lo
  hi := y.hi
  bounds env := (x.bounds env).seq (y.bounds env)
  guards env := x.guards env ++ y.guards env
  conditions env := x.conditions env ∧ y.conditions env ∧ x.hi env = y.lo env ∧
    ReadsOnly (x.guards env) (sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 b)
  isExact := x.isExact && y.isExact
  error_zero h env := by
    have hh : x.isExact = true ∧ y.isExact = true := by
      simpa only [Bool.and_eq_true] using h
    exact Bounds.seq_error_zero _ _ (x.error_zero hh.1 env) (y.error_zero hh.2 env)
  produced env h := by
    obtain ⟨P, S, J, hx⟩ := x.produced env h.1
    obtain ⟨Q, T, I, hy⟩ := y.produced env h.2.1
    have hr := h.2.2.2
    rw [source_eq hy.source] at hr
    rw [← h.2.2.1] at hy
    exact ⟨_, _, _, hx.seq hy hr⟩

noncomputable def cif {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (record : GExpr) (d : Draft ctx sf st body) : Draft ctx (sf+1) st (.cif record body) where
  out := .cond ⟨record, .c⟩ d.out
  after := d.after
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds env := ⟨(d.bounds env).error, (d.bounds env).targetAmp + 1,
    ((d.bounds env).junkAmp + 1) * ExactChannelBounds.factor
      (Com.meas (record.eval env ctx.ae)
        (sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 body) Com.cskip),
    (d.bounds env).junkAmp + 1⟩
  guards env := record.eval env ctx.ae :: d.guards env
  conditions env := d.conditions env ∧ record.eval env ctx.ae < ctx.D ∧
    ReadOnly (record.eval env ctx.ae) (sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 body)
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := d.produced env h.1
    have hr := h.2.2
    rw [source_eq hp.source] at hr
    refine ⟨_, _, ConditionalCapsule.conditionalJ (record.eval env ctx.ae) J,
      hp.source.cif record, hp.allocated.cond_c record, ?_⟩
    simpa only [source_eq hp.source] using hp.region.cif_bounded h.2.1 hr

def targetAssociation {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : Draft ctx sf st src) (out : QParamPPMAST)
    (shape : Nonempty (AllocatedAssociation.Shape d.out out)) : Draft ctx sf st src :=
  { d with
    out := out
    produced env h := by
      obtain ⟨P, S, J, hp⟩ := d.produced env h
      obtain ⟨shape⟩ := shape
      exact ⟨P, S, J, hp.source, shape.allocated hp.allocated, hp.region⟩ }

def adapt {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st src) :
    Option (Draft ctx sf st src) :=
  match ha : allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) st.base st.cmap out with
  | none => none
  | some (c, base, cmap) => some {
      out := out, after := ⟨base, cmap⟩, next := next,
      lo := d.lo, hi := d.hi, bounds := d.bounds, guards := d.guards,
      conditions env := d.conditions env ∧
        allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) st.base st.cmap d.out =
          some (c, d.after.base, d.after.cmap)
      isExact := d.isExact, error_zero := d.error_zero
      produced env h := by
        obtain ⟨P, S, J, hp⟩ := d.produced env h.1
        obtain ⟨c', actual, hold, hd, he⟩ := hp.allocated
        have hc : c = c' := (Prod.mk.inj (Option.some.inj (h.2.symm.trans hold))).1
        subst c'
        exact ⟨P, S, J, hp.source, ⟨c, actual, ha, hd, he⟩, hp.region⟩ }

theorem adapt_out {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {out : QParamPPMAST} {next : GExpr} {d result : Draft ctx sf st src}
    (h : adapt out next d = some result) : result.out = out ∧ result.next = next := by
  unfold adapt at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

def finish {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st src) :
    Option (Draft ctx sf st src) :=
  if d.out = out then some { d with next := next }
  else
    match AllocatedAssociation.relate d.out out with
    | some shape => some { targetAssociation d out ⟨shape⟩ with next := next }
    | none => adapt out next d

theorem finish_out {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {out : QParamPPMAST} {next : GExpr} {d result : Draft ctx sf st src}
    (h : finish out next d = some result) : result.out = out ∧ result.next = next := by
  unfold finish at h
  split at h
  · rename_i same
    cases h
    exact ⟨same, rfl⟩
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · exact adapt_out h

#verify_clean of_plain
#verify_clean seq
#verify_clean cif
#verify_clean targetAssociation
#verify_clean adapt
#verify_clean adapt_out
#verify_clean finish
#verify_clean finish_out

end FormalRV.QParamSpecPPM.GuardedProductionDraft
