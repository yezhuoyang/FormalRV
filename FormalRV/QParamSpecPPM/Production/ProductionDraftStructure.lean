import FormalRV.QParamSpecPPM.Production.ProductionDraft

/-!
# Structural obligation factories for production drafts

This module adds the structural draft factories `retainedFrame`, `measure`, `printedMeasure`, `ite`,
`forRange`, `forRangeH` and `call`. Loops quantify generated child obligations without unrolling syntax.
Calls keep the actual lookup, arity, compilation and capture checks.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedPacketProducer
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)

noncomputable def retainedFrame (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr)
    (site : GExpr) (r : RetainedFramePacket.Recipe) : Draft ctx sf st off r.source where
  out := r.target
  after := st
  next := site
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae
  bounds env := retainedFrameBounds ctx.dim (off.eval env ctx.ae) env ctx.ae r
  conditions env := r.depth ≤ sf ∧ r.within ctx.D (off.eval env ctx.ae) env ctx.ae ∧
    ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim
  isExact := true
  error_zero _ _ := rfl
  checked env h := Checked.retainedFrame sf env st ctx.M _ r h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2

noncomputable def measure (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr)
    (site q r : GExpr) : Draft ctx (sf+1) st off (.measure q r) where
  out := .meas q r
  after := st
  next := site
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae
  bounds env := measurementBounds ctx.dim (off.eval env ctx.ae) env ctx.ae q r
  conditions env := off.eval env ctx.ae + q.eval env ctx.ae < ctx.D ∧
    r.eval env ctx.ae < ctx.D ∧
    ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim
  isExact := true
  error_zero _ _ := rfl
  checked env h := by
    obtain ⟨hq, hr, hD, hc, hM⟩ := h
    exact Checked.measure sf env st ctx.M _ q r
      (by simpa only [Context.cfgAt] using! hq) hr hD hc hM

noncomputable def printedMeasure (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr)
    (site q r : GExpr) : Draft ctx (sf+1) st off (.measure q r) where
  out := SingleZMeasurement.target q r
  after := st
  next := site
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae
  bounds env := measurementBounds ctx.dim (off.eval env ctx.ae) env ctx.ae q r
  conditions env := off.eval env ctx.ae + q.eval env ctx.ae < ctx.D ∧
    r.eval env ctx.ae < ctx.D ∧
    r.eval env ctx.ae ≠ off.eval env ctx.ae + q.eval env ctx.ae ∧ ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim ∧
    ctx.ma.eval env ctx.ae = ctx.M
  isExact := true
  error_zero _ _ := rfl
  checked env h := by
    obtain ⟨hq, hr, hqr, hD, hc, hM, hm⟩ := h
    exact Checked.printedMeasure sf env st ctx.M _ q r
      (by simpa only [Context.cfgAt] using! hq) hr
      (by simpa only [Context.cfgAt] using! hqr) hD hc hM hm

def ite {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ} {off : GExpr} (guard : GPred)
    (x : Draft ctx sf st off a) (y : Draft ctx sf ⟨x.after.base, st.cmap⟩ off b) :
    Draft ctx (sf+1) st off (.ite guard a b) where
  out := .ite guard x.out y.out
  after := ⟨y.after.base, st.cmap⟩
  next := y.next
  lo := x.lo
  hi := y.hi
  bounds env := if guard.eval env ctx.ae then x.bounds env else y.bounds env
  conditions env := x.conditions env ∧ y.conditions env ∧ x.hi env = y.lo env
  isExact := x.isExact && y.isExact
  error_zero h env := by
    have hh : x.isExact = true ∧ y.isExact = true := by
      simpa only [Bool.and_eq_true] using! h
    split <;> first | exact x.error_zero hh.1 env | exact y.error_zero hh.2 env
  checked env h := by
    have hx := x.checked env h.1
    rw [h.2.2] at hx
    exact Checked.ite guard hx (y.checked env h.2.1)

def forRange {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ} {off : GExpr}
    (v : String) (lo hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : Draft ctx sf (loopInside st v lo hi out) off body) :
    Draft ctx (sf+1) st off (.forRange v lo hi body) where
  out := .forRange v lo hi out
  after := loopAfter st v lo hi out
  next := next
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae +
    (recordPitch v hi (mWidth out)).eval env ctx.ae * (hi.eval env ctx.ae - lo.eval env ctx.ae)
  bounds env := Bounds.loop
    (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
    (hi.eval env ctx.ae - lo.eval env ctx.ae)
  conditions env :=
    d.out = out ∧ recordLayoutOK v hi out = true ∧
    allocCircAt ctx.ab ctx.mb ctx.ma off
      (loopInside st v lo hi out).base st.cmap out =
        some (bodyCirc, d.after.base, d.after.cmap) ∧
    ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae +
      (recordPitch v hi (mWidth out)).eval env ctx.ae *
        (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧ ctx.M < ctx.dim ∧
    -- ⚠ THE OFFSET MUST NOT NAME THE LOOP BINDER. The body is checked with `v` pushed onto
    --   `env`, so an offset mentioning `v` would denote a DIFFERENT wire on every trip and the
    --   per-trip certificates would not compose. Trivial for a closed offset, which is what
    --   every embedding in this corpus uses.
    (∀ k, off.eval ((v, lo.eval env ctx.ae + k) :: env) ctx.ae = off.eval env ctx.ae) ∧
    ∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
      d.conditions ((v, lo.eval env ctx.ae + k) :: env) ∧
      d.lo ((v, lo.eval env ctx.ae + k) :: env) = recordStart (ctx.cfgAt off) st env ctx.ae +
        (recordPitch v hi (mWidth out)).eval env ctx.ae * k ∧
      d.hi ((v, lo.eval env ctx.ae + k) :: env) = recordStart (ctx.cfgAt off) st env ctx.ae +
        (recordPitch v hi (mWidth out)).eval env ctx.ae * (k+1)
  isExact := d.isExact
  error_zero h env := Bounds.loop_error_zero _ _
    (fun k ↦ d.error_zero h ((v, lo.eval env ctx.ae + k) :: env))
  checked env h := by
    obtain ⟨hout, hlayout, ha, hD, hr, hM, hoff, hchild⟩ := h
    apply Checked.forRange v lo hi bodyCirc
      (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env)) hlayout ha hD hr hM
    intro k hk
    obtain ⟨hc, hlo, hhi⟩ := hchild k hk
    have hp := d.checked _ hc
    simpa only [hout, hlo, hhi, hoff k] using! hp

def forRangeH {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ} {off : GExpr}
    (v : String) (lo hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : Draft ctx sf (loopInside st v lo hi out) off body) :
    Draft ctx (sf+1) st off (.forRangeH v lo hi body) where
  out := .forRangeH v lo hi out
  after := loopAfter st v lo hi out
  next := next
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae +
    (recordPitch v hi (mWidth out)).eval env ctx.ae * (hi.eval env ctx.ae - lo.eval env ctx.ae)
  bounds env := Bounds.loop
    (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
    (hi.eval env ctx.ae - lo.eval env ctx.ae)
  conditions env :=
    d.out = out ∧ recordLayoutOK v hi out = true ∧
    allocCircAt ctx.ab ctx.mb ctx.ma off
      (loopInside st v lo hi out).base st.cmap out =
        some (bodyCirc, d.after.base, d.after.cmap) ∧
    ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae +
      (recordPitch v hi (mWidth out)).eval env ctx.ae *
        (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧ ctx.M < ctx.dim ∧
    -- ⚠ THE OFFSET MUST NOT NAME THE LOOP BINDER. The body is checked with `v` pushed onto
    --   `env`, so an offset mentioning `v` would denote a DIFFERENT wire on every trip and the
    --   per-trip certificates would not compose. Trivial for a closed offset, which is what
    --   every embedding in this corpus uses.
    (∀ k, off.eval ((v, lo.eval env ctx.ae + k) :: env) ctx.ae = off.eval env ctx.ae) ∧
    ∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
      d.conditions ((v, lo.eval env ctx.ae + k) :: env) ∧
      d.lo ((v, lo.eval env ctx.ae + k) :: env) = recordStart (ctx.cfgAt off) st env ctx.ae +
        (recordPitch v hi (mWidth out)).eval env ctx.ae * k ∧
      d.hi ((v, lo.eval env ctx.ae + k) :: env) = recordStart (ctx.cfgAt off) st env ctx.ae +
        (recordPitch v hi (mWidth out)).eval env ctx.ae * (k+1)
  isExact := d.isExact
  error_zero h env := Bounds.loop_error_zero _ _
    (fun k ↦ d.error_zero h ((v, lo.eval env ctx.ae + k) :: env))
  checked env h := by
    obtain ⟨hout, hlayout, ha, hD, hr, hM, hoff, hchild⟩ := h
    apply Checked.forRangeH v lo hi bodyCirc
      (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env)) hlayout ha hD hr hM
    intro k hk
    obtain ⟨hc, hlo, hhi⟩ := hchild k hk
    have hp := d.checked _ hc
    simpa only [hout, hlo, hhi, hoff k] using! hp

def call {ctx : Context} {sf : Nat} {st : Cursor} {off : GExpr}
    (name : String) (args : List GExpr) (g : GadgetDef) (pg : PPMGadget)
    (hg : ctx.gs.find name = some g)
    (hp : ctx.compilerGs.find? (fun d ↦ d.name == name) = some pg)
    (d : Draft ctx sf st off (sourceBody g args)) :
    Draft ctx (sf+1) st off (.call name args MapExpr.idM) where
  out := d.out
  after := d.after
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions env := isRev name = false ∧ pg.params = g.params ∧
    g.params.length = args.length ∧ Circ.toQParamPPMAST g.body = some pg.body ∧
    SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true ∧
    SourceScopedSubstitution.forwardCalls ctx.gs g.body = true ∧
    FormalRV.QParam.depth g.body ≤ sf ∧ d.conditions env
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := by
    obtain ⟨hfwd, hparams, harity, hcompile, hcap, hcalls, hf, hchild⟩ := h
    exact Checked.call args
      (.of_raw ⟨hg, hp, hfwd, hparams, harity, hcompile⟩)
      hcap hcalls hf (d.checked env hchild)

#verify_clean forRange
#verify_clean forRangeH
#verify_clean measure
#verify_clean printedMeasure
#verify_clean retainedFrame
#verify_clean ite
#verify_clean call

end FormalRV.QParamSpecPPM.ProductionDraft
