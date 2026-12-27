import FormalRV.QParamSpecPPM.SpecTransport.ScopedProducedSpec
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProductionBounds

/-!
# Production drafts: generated obligations and their assembly

This module defines generated obligations and their checked structural assembly. A `Draft` contains only
syntax, scalar summaries and a proof that its generated conditions imply `Checked`; the compilation
`Context` fixes the placement. The leaf constructors are `skip`, `run`, `cliffordRun`, `boundedRun`,
`rz` and `controlledRz`, and the combinators `normalize`, `seq`, `reassociate`, `targetAssociation`,
`adapt` and `embed`; `produced` extracts the result. The frontend constructs drafts; program clients do
not construct the proof tree.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedPacketProducer
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged target)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)

structure Context where
  gs : GadgetEnv
  compilerGs : PPMGadgetEnv
  pgs : PPMGadgetEnv
  policy : Synthesis.Policy
  tf : Nat
  ae : ArrEnv
  dim : Nat
  D : Nat
  M : Nat
  ab : GExpr
  mb : GExpr
  ma : GExpr

/-- The placement at a given data offset. Freeing this argument is what lets an embedded
child be drafted: `Checked.embed` wants its child at `{cfg with dataOff := .add cfg.dataOff shift}`,
which is `ctx.cfgAt (.add off shift)` — expressible without touching `Context` itself. -/
def Context.cfgAt (ctx : Context) (off : GExpr) : Placement := ⟨ctx.ab, ctx.mb, ctx.ma, off⟩

/-- ⚠ Definitionally the placement this file carried before the offset was freed, so every
client pinned at `.lit 0` — which is every client but `embed` — sees unchanged terms. -/
def Context.cfg (ctx : Context) : Placement := ctx.cfgAt (.lit 0)

structure Draft (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr) (src : Circ) where
  out : QParamPPMAST
  after : Cursor
  next : GExpr
  lo : VarEnv → Nat
  hi : VarEnv → Nat
  bounds : VarEnv → Bounds
  conditions : VarEnv → Prop
  isExact : Bool
  error_zero : isExact = true → ∀ env, (bounds env).error = 0
  checked : ∀ env, conditions env →
    Checked ctx.gs ctx.compilerGs (ctx.cfgAt off) ctx.ae ctx.dim ctx.D sf env st after
      (off.eval env ctx.ae) ctx.M (lo env) (hi env) src out (bounds env)

def skip (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr) (site : GExpr) :
    Draft ctx (sf+1) st off .skip where
  out := .nop
  after := st
  next := site
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae
  bounds _ := Bounds.exact
  conditions env := ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim
  isExact := true
  error_zero _ _ := rfl
  checked env h := Checked.skip sf env st _ ctx.M _ h.1 h.2.1 h.2.2

noncomputable def run (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr) (site : GExpr)
    (c : Circ) : Draft ctx sf st off c where
  out := target site c
  after := PrimitiveRunAllocation.after (ctx.cfgAt off) st (merged c)
  next := ScopedRunAllocation.finalBase site (merged c)
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae + 3 * preparationCount (merged c)
  bounds env := runBounds ctx.gs sf (ctx.cfgAt off) st ctx.ae ctx.dim env site c
  conditions env := depth c ≤ sf ∧
    RunCertificateProducer.check ctx.D env ctx.ae (off.eval env ctx.ae) c = true ∧
    ScopedCheckedRunIntervals.backendCheck c = true ∧
    ctx.D ≤ ancStart (ctx.cfgAt off) env ctx.ae site ∧
    ancStart (ctx.cfgAt off) env ctx.ae site + preparationCount (merged c) ≤
      recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae + 3 * preparationCount (merged c) ≤ ctx.M ∧
    ctx.ma.eval env ctx.ae = ctx.M ∧ ctx.M < ctx.dim
  isExact := true
  error_zero _ _ := rfl
  checked env h := by
    obtain ⟨hf, hc, hb, hda, har, hrm, hm, hdim⟩ := h
    have hp := Checked.run (gs := ctx.gs) (rawGs := ctx.compilerGs) (cfg := ctx.cfgAt off)
      (ae := ctx.ae) (dim := ctx.dim) (D := ctx.D) sf env st site c hf hc hb hda har
      (by simpa only [Context.cfg,
        Context.cfgAt, hm] using! hrm) (by simpa only [Context.cfg, Context.cfgAt, hm] using! hdim)
    simpa only [Context.cfg, Context.cfgAt, nexpr_eval, hm] using! hp

noncomputable def cliffordRun (ctx : Context) (sf : Nat) (st : Cursor)
    (off site : GExpr) (c : Circ) (ht : CliffordRunContraction.check c = true) :
    Draft ctx sf st off c where
  out := target site c
  after := PrimitiveRunAllocation.after (ctx.cfgAt off) st (merged c)
  next := ScopedRunAllocation.finalBase site (merged c)
  lo := (run ctx sf st off site c).lo
  hi := (run ctx sf st off site c).hi
  bounds _ := Bounds.exact
  conditions := (run ctx sf st off site c).conditions
  isExact := true
  error_zero _ _ := rfl
  checked env h := by
    obtain ⟨hf, hc, hb, hda, har, hrm, hm, hdim⟩ := h
    have hp := Checked.cliffordRun (gs := ctx.gs) (rawGs := ctx.compilerGs)
      (cfg := ctx.cfgAt off) (ae := ctx.ae) (dim := ctx.dim) (D := ctx.D)
      sf env st site c hf hc hb ht hda har
      (by simpa only [Context.cfg, Context.cfgAt, hm] using! hrm)
      (by simpa only [Context.cfg, Context.cfgAt, hm] using! hdim)
    simpa only [run, Context.cfg, Context.cfgAt, nexpr_eval, hm] using! hp

noncomputable def boundedRun (ctx : Context) (sf : Nat) (st : Cursor)
    (off site : GExpr) (c : Circ) : Draft ctx sf st off c :=
  if ht : CliffordRunContraction.check c = true then cliffordRun ctx sf st off site c ht
  else run ctx sf st off site c

noncomputable def rz (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr)
    (site q k : GExpr) : Draft ctx (sf+1) st off (.Rz q k) where
  out := .nop
  after := st
  next := site
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae
  bounds env := rzBounds env ctx.ae k
  conditions env := off.eval env ctx.ae + q.eval env ctx.ae < ctx.D ∧
    ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim
  isExact := false
  error_zero h := by cases h
  checked env h := Checked.rz sf env st ctx.M _ q k
    (by simpa only [Context.cfgAt] using! h.1)
    h.2.1 h.2.2.1 h.2.2.2

noncomputable def controlledRz (ctx : Context) (sf : Nat) (st : Cursor) (off : GExpr)
    (site q t k : GExpr) : Draft ctx (sf+2) st off (.ctrl q (.Rz t k)) where
  out := .nop
  after := st
  next := site
  lo env := recordStart (ctx.cfgAt off) st env ctx.ae
  hi env := recordStart (ctx.cfgAt off) st env ctx.ae
  bounds env := rzBounds env ctx.ae k
  conditions env := off.eval env ctx.ae + q.eval env ctx.ae < ctx.D ∧
    off.eval env ctx.ae + t.eval env ctx.ae < ctx.D ∧
    q.eval env ctx.ae ≠ t.eval env ctx.ae ∧
    ctx.D ≤ recordStart (ctx.cfgAt off) st env ctx.ae ∧
    recordStart (ctx.cfgAt off) st env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim
  isExact := false
  error_zero h := by cases h
  checked env h := Checked.controlledRz sf env st ctx.M _ q t k
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

def normalize {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {off : GExpr} (d : Draft ctx sf st off src) : Draft ctx sf st off src where
  out := DJTransport.normApp d.out
  after := d.after
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions env := d.conditions env ∧ AllocatedNormalization.runFragment d.out = true
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := Checked.normalize
    (ScopedCheckedRunLoops.BodySyntax.normalized h.2) (d.checked env h.1)

def seq {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ}
    {off : GExpr} (x : Draft ctx sf st off a) (y : Draft ctx sf x.after off b) :
    Draft ctx (sf+1) st off (.seq a b) where
  out := .app x.out y.out
  after := y.after
  next := y.next
  lo := x.lo
  hi := y.hi
  bounds env := (x.bounds env).seq (y.bounds env)
  conditions env := x.conditions env ∧ y.conditions env ∧ x.hi env = y.lo env
  isExact := x.isExact && y.isExact
  error_zero h env := by
    have hh : x.isExact = true ∧ y.isExact = true := by
      simpa only [Bool.and_eq_true] using! h
    exact Bounds.seq_error_zero _ _ (x.error_zero hh.1 env) (y.error_zero hh.2 env)
  checked env h := by
    have hx := x.checked env h.1
    have hy := y.checked env h.2.1
    rw [← h.2.2] at hy
    exact Checked.seq hx hy

/-- Regroup source sequences using a generated syntactic certificate. Both the certificate
and the change of source fuel are checked; all quantitative bounds are inherited unchanged. -/
def reassociate {ctx : Context} {sf : Nat} {st : Cursor} {src grouped : Circ}
    {off : GExpr} (shape : SourceSequenceAssociation.Shape grouped src)
    (d : Draft ctx sf st off grouped) :
    Draft ctx (sf+1) st off src where
  out := d.out
  after := d.after
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions env := d.conditions env ∧ shape.check ctx.gs (sf+1) = true ∧
    groundAfter ctx.gs sf grouped = true
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := Checked.reassociate shape h.2.1 h.2.2 (Nat.le_succ sf) (d.checked env h.1)

/-- Exact target association preserves the actual allocated channel and both cursor fields. -/
def targetAssociation {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {off : GExpr} (d : Draft ctx sf st off src) (out : QParamPPMAST) (next : GExpr)
    (shape : AllocatedAssociation.Shape d.out out) : Draft ctx sf st off src where
  out := out
  after := d.after
  next := next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := Checked.targetAssociation shape (d.checked env h)

/-- Compare actual allocator syntax, including every record control and returned map.
An unprovable comparison stays an explicit condition; it is never a semantic assumption. -/
def adapt {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {off : GExpr} (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st off src) :
    Option (Draft ctx sf st off src) :=
  match ha : allocCircAt ctx.ab ctx.mb ctx.ma off st.base st.cmap out with
  | none => none
  | some (c, base, cmap) => some {
      out := out
      after := ⟨base, cmap⟩
      next := next
      lo := d.lo
      hi := d.hi
      bounds := d.bounds
      conditions env := d.conditions env ∧
        allocCircAt ctx.ab ctx.mb ctx.ma off st.base st.cmap d.out =
          some (c, d.after.base, d.after.cmap)
      isExact := d.isExact
      error_zero := d.error_zero
      checked env h := Checked.reallocate c h.2 ha (d.checked env h.1) }

theorem adapt_out {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {off : GExpr} {out : QParamPPMAST} {next : GExpr} {d result : Draft ctx sf st off src}
    (h : adapt out next d = some result) : result.out = out ∧ result.next = next := by
  unfold adapt at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

/-- ★★ **the embed combinator.** A child drafted at `off + shift` becomes a parent at `off`
carrying `Circ.embed shift`. Every quantitative summary is inherited unchanged: an embedding moves
where the child's wires land, not how many records or how much error it costs — `recordStart`
reads `mBase` and the cursor, never `dataOff`.

⚠ This is the constructor that blocks whole-program Shor through the production route
(`shProgCtrlFree` contains exactly one `.embed`, inside its modmult loop). The semantics under it
is `ScopedProgramBranches.Packet.embed`, proved long before this and never wired up; nothing new
is assumed here. -/
def embed {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ} {off : GExpr} (shift : GExpr)
    (d : Draft ctx sf st (.add off shift) src) :
    Draft ctx (sf+1) st off (.embed shift src) where
  out := .embed shift d.out
  after := d.after
  next := d.next
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := Checked.embed shift (d.checked env h)

theorem produced {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {off : GExpr} (d : Draft ctx sf st off src) (env : VarEnv) (h : d.conditions env) :
    Produced ctx.gs sf (ctx.cfgAt off) st d.after ctx.ae ctx.dim env (off.eval env ctx.ae)
      ctx.D ctx.M
      (d.lo env) (d.hi env) src d.out (d.bounds env) := produce (d.checked env h)

#verify_clean skip
#verify_clean run
#verify_clean rz
#verify_clean controlledRz
#verify_clean normalize
#verify_clean seq
#verify_clean reassociate
#verify_clean targetAssociation
#verify_clean adapt
#verify_clean embed
#verify_clean adapt_out
#verify_clean produced

#verify_clean cliffordRun
#verify_clean boundedRun

end FormalRV.QParamSpecPPM.ProductionDraft
