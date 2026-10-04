import FormalRV.QParamSpecPPM.CitedCompilerCorrectness
import FormalRV.QParamSpecPPM.ProductionDraft

/-! Draft composition with retained target calls. Local drafts still come from the production
frontend. A callee draft is indexed by the declarations selected from the two environments;
`call` generates the substitution checks and preserves its error and allocation summaries.
This is an assembly interface, not yet an automatic callee-certificate lookup frontend. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.CitedCallProducer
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
  checked : ∀ env, conditions env →
    Checked ctx.gs ctx.compilerGs ctx.pgs ctx.ae ctx.dim sf tf (ctx.cfgAt off) env
      s0 after r0 records (off.eval env ctx.ae) ctx.D ctx.M (lo env) (hi env)
      src target (bounds env)

def ofLocal {ctx sf tf s0 r0 off src target} (s1 : Scope)
    (d : ProductionDraft.Draft ctx sf r0 off src) (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some (d.out, s1.next, s1.names)) : Draft ctx sf tf s0 r0 off src target where
  after := s1
  records := d.after
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := .region closed scope (d.checked env h)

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
  checked env h := .call sourceLookup targetLookup h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 (d.checked env h.2.2.2.2.2.2)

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
    have hh : x.isExact = true ∧ y.isExact = true := by
      simpa only [Bool.and_eq_true] using h
    exact Bounds.seq_error_zero _ _ (x.error_zero hh.1 env) (y.error_zero hh.2 env)
  checked env h := by
    have hx := x.checked env h.1
    rw [h.2.2] at hx
    exact .seq hx (y.checked env h.2.1)

def embed {ctx sf tf s0 r0 off src target} (shift : GExpr)
    (d : Draft ctx sf tf s0 r0 (.add off shift) src
      (target.substEWithAvoid (shift.freeVars []) [])) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off (.embed shift src) (.embed shift target) where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := .embed shift (d.checked env h)

def ite {ctx sf tf s0 r0 off a b ta tb} (guard : GPred)
    (x : Draft ctx sf tf s0 r0 off a ta)
    (y : Draft ctx sf tf ⟨x.after.next, s0.names⟩ ⟨x.records.base, r0.cmap⟩ off b tb) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off (.ite guard a b) (.ite guard ta tb) where
  after := ⟨y.after.next, []⟩
  records := ⟨y.records.base, r0.cmap⟩
  lo := x.lo
  hi := y.hi
  bounds env := if guard.eval env ctx.ae then x.bounds env else y.bounds env
  conditions env := x.conditions env ∧ y.conditions env ∧ x.hi env = y.lo env
  isExact := x.isExact && y.isExact
  error_zero h env := by
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    split
    · exact x.error_zero hx env
    · exact y.error_zero hy env
  checked env h := by
    have hx := x.checked env h.1
    rw [h.2.2] at hx
    exact .ite guard hx (y.checked env h.2.1)

def forRange {ctx sf tf s0 r0 off src body v lo hi}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRange v lo hi src) (.forRange v lo hi body) where
  after := layout.after
  records := layout.recordAfter
  lo := start
  hi env := start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae)
  bounds env := Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
    (hi.eval env ctx.ae - lo.eval env ctx.ae)
  conditions env := ctx.D ≤ start env ∧
    start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧
    ctx.M < ctx.dim ∧ ∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
      let inner := (v, lo.eval env ctx.ae + k) :: env
      off.eval inner ctx.ae = off.eval env ctx.ae ∧
      d.lo inner = start env + pitch env * k ∧
      d.hi inner = start env + pitch env * (k + 1) ∧ d.conditions inner
  isExact := d.isExact
  error_zero h env := Bounds.loop_error_zero _ _ (fun _ ↦ d.error_zero h _)
  checked env h := by
    apply Checked.forRange layout _ h.1 h.2.1 h.2.2.1
    intro k hk
    obtain ⟨hoff, hlo, hhi, hc⟩ := h.2.2.2 k hk
    have hd := d.checked _ hc
    rw [ancillas, records, hoff, hlo, hhi] at hd
    exact hd

def forRangeH {ctx sf tf s0 r0 off src body v lo hi}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeH v lo hi src) (.forRangeH v lo hi body) where
  after := layout.after
  records := layout.recordAfter
  lo := start
  hi env := start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae)
  bounds env := Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
    (hi.eval env ctx.ae - lo.eval env ctx.ae)
  conditions env := ctx.D ≤ start env ∧
    start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧
    ctx.M < ctx.dim ∧ ∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
      let inner := (v, lo.eval env ctx.ae + k) :: env
      off.eval inner ctx.ae = off.eval env ctx.ae ∧
      d.lo inner = start env + pitch env * k ∧
      d.hi inner = start env + pitch env * (k + 1) ∧ d.conditions inner
  isExact := d.isExact
  error_zero h env := Bounds.loop_error_zero _ _ (fun _ ↦ d.error_zero h _)
  checked env h := by
    apply Checked.forRangeH layout _ h.1 h.2.1 h.2.2.1
    intro k hk
    obtain ⟨hoff, hlo, hhi, hc⟩ := h.2.2.2 k hk
    have hd := d.checked _ hc
    rw [ancillas, records, hoff, hlo, hhi] at hd
    exact hd

/-- An actual compiler result joined to the retained target draft. There is no expanded
target equality among the inputs. The resolved library must be the draft's environment. -/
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
          (g.draft.lo env) (g.draft.hi env)) actual S J (g.draft.bounds env).error :=
  CitedCompilerCorrectness.correct g.compiled g.library (g.draft.checked env h)

#verify_clean ofLocal
#verify_clean call
#verify_clean seq
#verify_clean embed
#verify_clean ite
#verify_clean forRange
#verify_clean forRangeH
#verify_clean Generated.correct

end FormalRV.QParamSpecPPM.CitedCallDraft
