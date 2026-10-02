import FormalRV.QParamSpecPPM.ScopedCallBoundary
import FormalRV.QParamSpecPPM.AllocatedBranches
import FormalRV.QParamSpecPPM.AllocatedNormalization
import FormalRV.QParamSpecPPM.BoundedAllocatedLoops

/-!
# Compositional meaning of retained target calls

`Runs` interprets a target call by looking up its declared body and citing a derivation for
that body at the checked arguments and allocation state. The target index remains `.call`.
The finite derivation excludes circular assumptions. Local regions use the existing scoper,
record allocator and circuit semantics; their syntax must contain no calls.

`Runs.sound` relates this meaning to the existing scoped interpreter. Expanded syntax occurs
only in that adequacy proof, not in the call rule's interface. A caller can therefore reuse an
opaque callee theorem without reducing its transitive call tree.

Ancilla names are private to a call, as in `ScopedCalls.inlineAt`. Measurement cursor and
bindings follow the existing allocator exactly. This does not assert that record bindings are
private or that the legacy unscoped interpreter has the same meaning.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallSemantics

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM.ContextualAllocation

/-- Syntax admission for a local region. Refused primitive operations still require successful
scoping and allocation; this predicate alone does not confer execution meaning. -/
def callFree : QParamPPMAST → Bool
  | .call .. => false
  | .app a b | .ite _ a b => callFree a && callFree b
  | .cond _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b => callFree b
  | _ => true

/-- The two pieces of private ancilla allocation state. Record state is a separate `Cursor`. -/
structure Scope where
  next : GExpr
  names : AMap

/-- Symbolic allocation evidence for a loop, including the body at zero trips. These fields
are syntax checks. They do not assume a channel equation or a loop correctness theorem. -/
structure LoopLayout (gs : PPMGadgetEnv) (fuel : Nat) (cfg : Placement)
    (s0 : Scope) (r0 : Cursor) (v : String) (lo hi : GExpr) (body : QParamPPMAST) where
  counted : QParamPPMAST
  width : GExpr
  countedNames : AMap
  count : inlineAt gs fuel (.lit 0) [] body = some (counted, width, countedNames)
  pitch : GExpr
  footprint : loopFootprint v hi width = some pitch
  hygiene : loopLayoutOK v lo s0.next pitch = true
  out : QParamPPMAST
  bodyScope : Scope
  scope : inlineAt gs fuel (addIndex s0.next (mulIndex (loopOrdinal v lo) pitch)) [] body =
    some (out, bodyScope.next, bodyScope.names)
  bodyAfter : Cursor
  bodyCirc : Circ
  recordLayout : recordLayoutOK v hi out = true
  allocation : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
    (.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth out)))) r0.cmap out =
      some (bodyCirc, bodyAfter.base, bodyAfter.cmap)

def LoopLayout.inside {gs fuel cfg s0 r0 v lo hi body}
    (l : LoopLayout gs fuel cfg s0 r0 v lo hi body) : Scope :=
  ⟨addIndex s0.next (mulIndex (loopOrdinal v lo) l.pitch), []⟩

def LoopLayout.after {gs fuel cfg s0 r0 v lo hi body}
    (l : LoopLayout gs fuel cfg s0 r0 v lo hi body) : Scope :=
  ⟨addIndex s0.next (mulIndex (.sub hi lo) l.pitch), []⟩

def LoopLayout.recordInside {gs fuel cfg s0 r0 v lo hi body}
    (l : LoopLayout gs fuel cfg s0 r0 v lo hi body) : Cursor :=
  ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth l.out))), r0.cmap⟩

def LoopLayout.recordAfter {gs fuel cfg s0 r0 v lo hi body}
    (l : LoopLayout gs fuel cfg s0 r0 v lo hi body) : Cursor :=
  ⟨.add r0.base (.mul (.sub hi lo) (recordPitch v hi (mWidth l.out))), r0.cmap⟩

/-- Descending allocation uses the binder itself, with no ascending ordinal subtraction. -/
structure DownLayout (gs : PPMGadgetEnv) (fuel : Nat) (cfg : Placement)
    (s0 : Scope) (r0 : Cursor) (v : String) (hi : GExpr) (body : QParamPPMAST) where
  counted : QParamPPMAST
  width : GExpr
  countedNames : AMap
  count : inlineAt gs fuel (.lit 0) [] body = some (counted, width, countedNames)
  pitch : GExpr
  footprint : loopFootprint v hi width = some pitch
  hygiene : loopLayoutOK v (.lit 0) s0.next pitch = true
  out : QParamPPMAST
  bodyScope : Scope
  scope : inlineAt gs fuel (addIndex s0.next (mulIndex (.var v) pitch)) [] body =
    some (out, bodyScope.next, bodyScope.names)
  bodyAfter : Cursor
  bodyCirc : Circ
  recordLayout : recordLayoutOK v hi out = true
  allocation : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
    (.add r0.base (.mul (.var v) (recordPitch v hi (mWidth out)))) r0.cmap out =
      some (bodyCirc, bodyAfter.base, bodyAfter.cmap)

def DownLayout.inside {gs fuel cfg s0 r0 v hi body}
    (l : DownLayout gs fuel cfg s0 r0 v hi body) : Scope :=
  ⟨addIndex s0.next (mulIndex (.var v) l.pitch), []⟩

def DownLayout.after {gs fuel cfg s0 r0 v hi body}
    (l : DownLayout gs fuel cfg s0 r0 v hi body) : Scope :=
  ⟨addIndex s0.next (mulIndex hi l.pitch), []⟩

def DownLayout.recordInside {gs fuel cfg s0 r0 v hi body}
    (l : DownLayout gs fuel cfg s0 r0 v hi body) : Cursor :=
  ⟨.add r0.base (.mul (.var v) (recordPitch v hi (mWidth l.out))), r0.cmap⟩

def DownLayout.recordAfter {gs fuel cfg s0 r0 v hi body}
    (l : DownLayout gs fuel cfg s0 r0 v hi body) : Cursor :=
  ⟨.add r0.base (.mul hi (recordPitch v hi (mWidth l.out))), r0.cmap⟩

/-- A finite execution derivation in a fixed, resolved gadget environment. Identity calls
preserve data placement; shifted calls can be expressed by the existing `embed` constructor.
Unsupported maps have no call rule in this fragment. -/
inductive Runs (gs : PPMGadgetEnv) (ae : ArrEnv) (dim : Nat) :
    Nat → Placement → VarEnv → Scope → Scope → Cursor → Cursor →
      QParamPPMAST → BaseCom dim → Prop where
  | region {fuel cfg env s0 s1 r0 r1 p out C}
      (closed : callFree p = true)
      (scope : inlineAt gs fuel s0.next s0.names p = some (out, s1.next, s1.names))
      (allocated : AllocatedAs cfg r0 r1 ae dim env out C) :
      Runs gs ae dim fuel cfg env s0 s1 r0 r1 p C
  | app {fuel cfg env s0 s1 s2 r0 r1 r2 a b A B}
      (left : Runs gs ae dim fuel cfg env s0 s1 r0 r1 a A)
      (right : Runs gs ae dim fuel cfg env s1 s2 r1 r2 b B) :
      Runs gs ae dim (fuel + 1) cfg env s0 s2 r0 r2 (.app a b) (Com.useq A B)
  | call {fuel cfg env s0 next names r0 r1 name pg args C}
      (lookup : gs.find? (fun g ↦ g.name == name) = some pg)
      (arity : pg.params.length = args.length)
      (child : Runs gs ae dim fuel cfg env ⟨s0.next, []⟩ ⟨next, names⟩ r0 r1
        (ScopedCallBoundary.targetBody pg args s0.next) C) :
      Runs gs ae dim (fuel + 1) cfg env s0 ⟨next, []⟩ r0 r1
        (.call name args MapExpr.idM) C
  | embed {fuel cfg env s0 s1 r0 r1 shift body C}
      (child : Runs gs ae dim fuel { cfg with dataOff := .add cfg.dataOff shift }
        env s0 s1 r0 r1 (body.substEWithAvoid (shift.freeVars []) []) C) :
      Runs gs ae dim (fuel + 1) cfg env s0 s1 r0 r1 (.embed shift body) C
  | cond {fuel cfg env s0 next names r0 r1 c wire body C}
      (bound : AllocatedNormalization.controlWire r0 c = some wire)
      (child : Runs gs ae dim fuel cfg env s0 ⟨next, names⟩ r0 r1 body C) :
      Runs gs ae dim (fuel + 1) cfg env s0 ⟨next, []⟩ r0 r1 (.cond c body)
        (Com.meas (wire.eval env ae) C Com.cskip)
  | ite {fuel cfg env s0 next last names0 names1 r0 r1 r2 guard a b A B}
      (left : Runs gs ae dim fuel cfg env s0 ⟨next, names0⟩ r0 r1 a A)
      (right : Runs gs ae dim fuel cfg env ⟨next, s0.names⟩ ⟨last, names1⟩
        ⟨r1.base, r0.cmap⟩ r2 b B) :
      Runs gs ae dim (fuel + 1) cfg env s0 ⟨last, []⟩ r0 ⟨r2.base, r0.cmap⟩
        (.ite guard a b) (if guard.eval env ae then A else B)
  | forRange {fuel cfg env s0 r0 v lo hi body} (F : Nat → BaseCom dim)
      (layout : LoopLayout gs fuel cfg s0 r0 v lo hi body)
      (child : ∀ k < hi.eval env ae - lo.eval env ae,
        Runs gs ae dim fuel cfg ((v, lo.eval env ae + k) :: env)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter body (F k)) :
      Runs gs ae dim (fuel + 1) cfg env s0 layout.after r0 layout.recordAfter
        (.forRange v lo hi body)
        ((List.range (hi.eval env ae - lo.eval env ae)).foldl
          (fun C k ↦ Com.useq C (F k)) Com.cskip)
  | forRangeH {fuel cfg env s0 r0 v lo hi body} (F : Nat → BaseCom dim)
      (layout : LoopLayout gs fuel cfg s0 r0 v lo hi body)
      (child : ∀ k < hi.eval env ae - lo.eval env ae,
        Runs gs ae dim fuel cfg ((v, lo.eval env ae + k) :: env)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter body (F k)) :
      Runs gs ae dim (fuel + 1) cfg env s0 layout.after r0 layout.recordAfter
        (.forRangeH v lo hi body)
        ((List.range (hi.eval env ae - lo.eval env ae)).foldr
          (fun k C ↦ Com.useq (F k) C) Com.cskip)

  | forRangeDown {fuel cfg env s0 r0 v hi body} (F : Nat → BaseCom dim)
      (layout : DownLayout gs fuel cfg s0 r0 v hi body)
      (child : ∀ k < hi.eval env ae,
        Runs gs ae dim fuel cfg ((v, k) :: env)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter body (F k)) :
      Runs gs ae dim (fuel + 1) cfg env s0 layout.after r0 layout.recordAfter
        (.forRangeDown v hi body)
        ((List.range (hi.eval env ae)).reverse.foldl
          (fun C k ↦ Com.useq C (F k)) Com.cskip)

/-- Adequacy is derived from the execution tree, never an input to a call constructor. -/
theorem Runs.sound {gs ae dim fuel cfg env s0 s1 r0 r1 p C}
    (h : Runs gs ae dim fuel cfg env s0 s1 r0 r1 p C) :
    ∃ out, inlineAt gs fuel s0.next s0.names p = some (out, s1.next, s1.names) ∧
      AllocatedAs cfg r0 r1 ae dim env out C := by
  induction h with
  | region _ hs ha => exact ⟨_, hs, ha⟩
  | app _ _ iha ihb =>
    obtain ⟨a, ha, hA⟩ := iha
    obtain ⟨b, hb, hB⟩ := ihb
    exact ⟨.app a b, derives_app _ _ _ _ _ _ _ _ _ _ _ _ ha hb, hA.app hB⟩
  | call hg ha _ ih =>
    obtain ⟨out, hs, hc⟩ := ih
    exact ⟨out, ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ _ _ hg ha hs, hc⟩
  | embed _ ih =>
    obtain ⟨out, hs, c, C, ha, hd, he⟩ := ih
    refine ⟨.embed _ out, ?_, c, C, ha, hd, he⟩
    simp [inlineAt, hs]
  | cond hw _ ih =>
    obtain ⟨out, hs, ha⟩ := ih
    refine ⟨.cond _ out, ?_, AllocatedNormalization.cond hw ha⟩
    simp [inlineAt, hs]
  | ite _ _ iha ihb =>
    obtain ⟨a, ha, hA⟩ := iha
    obtain ⟨b, hb, hB⟩ := ihb
    refine ⟨.ite _ a b, ?_, hA.ite _ hB⟩
    simp [inlineAt, ha, hb]
  | forRange F l _ ih =>
    refine ⟨.forRange _ _ _ l.out, ?_,
      AllocatedAs.forRange_bounded _ _ _ _ F l.bodyCirc l.recordLayout l.allocation ?_⟩
    · simp [inlineAt, l.count, l.footprint, l.hygiene, l.scope, LoopLayout.after]
    · intro k hk
      obtain ⟨out, hs, ha⟩ := ih k hk
      have he := (Prod.mk.inj (Option.some.inj (l.scope.symm.trans hs))).1
      subst out
      exact ha
  | forRangeH F l _ ih =>
    refine ⟨.forRangeH _ _ _ l.out, ?_,
      AllocatedAs.forRangeH_bounded _ _ _ _ F l.bodyCirc l.recordLayout l.allocation ?_⟩
    · simp [inlineAt, l.count, l.footprint, l.hygiene, l.scope, LoopLayout.after]
    · intro k hk
      obtain ⟨out, hs, ha⟩ := ih k hk
      have he := (Prod.mk.inj (Option.some.inj (l.scope.symm.trans hs))).1
      subst out
      exact ha

  | forRangeDown F l _ ih =>
    refine ⟨.forRangeDown _ _ l.out, ?_,
      AllocatedAs.forRangeDown_bounded _ _ _ F l.bodyCirc l.recordLayout l.allocation ?_⟩
    · simp [inlineAt, l.count, l.footprint, l.hygiene, l.scope, DownLayout.after]
    · intro k hk
      obtain ⟨out, hs, ha⟩ := ih k hk
      have he := (Prod.mk.inj (Option.some.inj (l.scope.symm.trans hs))).1
      subst out
      exact ha

/-- The meaning of a saved target term starts with empty allocation maps and fresh cursors. -/
def Denotes (gs : PPMGadgetEnv) (ae : ArrEnv) (dim fuel : Nat) (ab mb ma : GExpr)
    (env : VarEnv) (p : QParamPPMAST) (C : BaseCom dim) : Prop :=
  ∃ s r, Runs gs ae dim fuel ⟨ab, mb, ma, .lit 0⟩ env
    ⟨.lit 0, []⟩ s ⟨.lit 0, []⟩ r p C

/-- A compositional derivation denotes the actual scoped interpreter's channel. -/
theorem Denotes.sound {gs ae dim fuel ab mb ma env p C}
    (h : Denotes gs ae dim fuel ab mb ma env p C) :
    ∃ actual, ScopedInterpretation.denoteExact gs fuel ae dim ab mb ma env p = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval C ρ := by
  obtain ⟨s, r, h⟩ := h
  obtain ⟨out, hs, ha⟩ := h.sound
  exact (ScopedInterpretation.RealizesExact.of_allocated
    (root_derives gs fuel p out s.next s.names hs) ha).denote

/-- Fixed inputs determine allocation states and the quantum channel. In particular a call
cannot cite an arbitrary implementation under the right name. -/
theorem Runs.deterministic {gs ae dim fuel cfg env s0 s1 s2 r0 r1 r2 p A B}
    (ha : Runs gs ae dim fuel cfg env s0 s1 r0 r1 p A)
    (hb : Runs gs ae dim fuel cfg env s0 s2 r0 r2 p B) :
    s1 = s2 ∧ r1 = r2 ∧ ∀ ρ, c_eval A ρ = c_eval B ρ := by
  obtain ⟨a, ha, hA⟩ := ha.sound
  obtain ⟨b, hb, hB⟩ := hb.sound
  have he := Option.some.inj (ha.symm.trans hb)
  have hab := (Prod.mk.inj he).1
  have hs := (Prod.mk.inj he).2
  have hscope : s1 = s2 := by cases s1; cases s2; simpa using hs
  subst b
  exact ⟨hscope, hA.unique hB⟩

/-- Missing names are a genuine refusal, not a zero or identity channel. -/
theorem Runs.missing_call {gs ae dim fuel cfg env s0 s1 r0 r1 name args place C}
    (missing : gs.find? (fun g ↦ g.name == name) = none) :
    ¬ Runs gs ae dim fuel cfg env s0 s1 r0 r1 (.call name args place) C := by
  intro h
  obtain ⟨out, hs, _⟩ := h.sound
  cases fuel <;> simp [inlineAt, missing] at hs

/-- Wrong arity also has no execution derivation. -/
theorem Runs.wrong_arity {gs ae dim fuel cfg env s0 s1 r0 r1 name args place pg C}
    (lookup : gs.find? (fun g ↦ g.name == name) = some pg)
    (arity : pg.params.length ≠ args.length) :
    ¬ Runs gs ae dim fuel cfg env s0 s1 r0 r1 (.call name args place) C := by
  intro h
  obtain ⟨out, hs, _⟩ := h.sound
  cases fuel <;> simp [inlineAt, lookup, arity] at hs

#verify_clean Runs.sound
#verify_clean Denotes.sound
#verify_clean Runs.deterministic
#verify_clean Runs.missing_call
#verify_clean Runs.wrong_arity

end FormalRV.QParamSpecPPM.CitedCallSemantics
