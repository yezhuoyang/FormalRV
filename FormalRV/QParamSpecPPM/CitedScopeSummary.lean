import FormalRV.QParamSpecPPM.CitedCallSemantics

/-! Syntax summaries for retained calls. Structural constructors cite child scoping equations
and record-width equations. They do not invoke the inliner on a parent or inspect a callee's
expanded syntax. The existential expansion is retained as an opaque implementation witness;
callers use its proved width and cursor effects. These summaries assert no quantum correctness. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedScopeSummary

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics

structure Summary (gs : PPMGadgetEnv) (fuel : Nat) (before : Scope) (src : QParamPPMAST) where
  out : QParamPPMAST
  after : Scope
  records : GExpr
  scope : inlineAt gs fuel before.next before.names src =
    some (out, after.next, after.names)
  width : mWidth out = records

def Summary.local {gs fuel before src out} {after : Scope}
    (_closed : callFree src = true)
    (scope : inlineAt gs fuel before.next before.names src =
      some (out, after.next, after.names)) : Summary gs fuel before src :=
  ⟨out, after, mWidth out, scope, rfl⟩

def Summary.app {gs fuel before a b} (x : Summary gs fuel before a)
    (y : Summary gs fuel x.after b) : Summary gs (fuel + 1) before (.app a b) where
  out := .app x.out y.out
  after := y.after
  records := .add x.records y.records
  scope := derives_app _ _ _ _ _ _ _ _ _ _ _ _ x.scope y.scope
  width := by simp only [mWidth, x.width, y.width]

def Summary.call {gs fuel before name args pg}
    (lookup : gs.find? (fun p ↦ p.name == name) = some pg)
    (arity : pg.params.length = args.length)
    (child : Summary gs fuel ⟨before.next, []⟩
      (ScopedCallBoundary.targetBody pg args before.next)) :
    Summary gs (fuel + 1) before (.call name args MapExpr.idM) where
  out := child.out
  after := ⟨child.after.next, []⟩
  records := child.records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ _ _ lookup arity child.scope
  width := child.width

def Summary.embed {gs fuel before body} (shift : GExpr)
    (child : Summary gs fuel before (body.substEWithAvoid (shift.freeVars []) [])) :
    Summary gs (fuel + 1) before (.embed shift body) where
  out := .embed shift child.out
  after := child.after
  records := child.records
  scope := by simp [inlineAt, child.scope]
  width := child.width

def Summary.cond {gs fuel before body} (guard : CSite)
    (child : Summary gs fuel before body) :
    Summary gs (fuel + 1) before (.cond guard body) where
  out := .cond guard child.out
  after := ⟨child.after.next, []⟩
  records := child.records
  scope := by simp [inlineAt, child.scope]
  width := child.width

def Summary.ite {gs fuel before a b} (guard : GPred) (x : Summary gs fuel before a)
    (y : Summary gs fuel ⟨x.after.next, before.names⟩ b) :
    Summary gs (fuel + 1) before (.ite guard a b) where
  out := .ite guard x.out y.out
  after := ⟨y.after.next, []⟩
  records := .add x.records y.records
  scope := by simp [inlineAt, x.scope, y.scope]
  width := by simp only [mWidth, x.width, y.width]

def Summary.forRange {gs fuel before v lo hi body}
    (count : Summary gs fuel ⟨.lit 0, []⟩ body) (pitch : GExpr)
    (footprint : loopFootprint v hi count.after.next = some pitch)
    (hygiene : loopLayoutOK v lo before.next pitch = true)
    (child : Summary gs fuel
      ⟨addIndex before.next (mulIndex (loopOrdinal v lo) pitch), []⟩ body) :
    Summary gs (fuel + 1) before (.forRange v lo hi body) where
  out := .forRange v lo hi child.out
  after := ⟨addIndex before.next (mulIndex (.sub hi lo) pitch), []⟩
  records := .mul (.sub hi lo) (recordPitch v hi child.records)
  scope := by simp [inlineAt, count.scope, footprint, hygiene, child.scope]
  width := by simp only [mWidth, child.width]

def Summary.forRangeH {gs fuel before v lo hi body}
    (count : Summary gs fuel ⟨.lit 0, []⟩ body) (pitch : GExpr)
    (footprint : loopFootprint v hi count.after.next = some pitch)
    (hygiene : loopLayoutOK v lo before.next pitch = true)
    (child : Summary gs fuel
      ⟨addIndex before.next (mulIndex (loopOrdinal v lo) pitch), []⟩ body) :
    Summary gs (fuel + 1) before (.forRangeH v lo hi body) where
  out := .forRangeH v lo hi child.out
  after := ⟨addIndex before.next (mulIndex (.sub hi lo) pitch), []⟩
  records := .mul (.sub hi lo) (recordPitch v hi child.records)
  scope := by simp [inlineAt, count.scope, footprint, hygiene, child.scope]
  width := by simp only [mWidth, child.width]

def Summary.forRangeDown {gs fuel before v hi body}
    (count : Summary gs fuel ⟨.lit 0, []⟩ body) (pitch : GExpr)
    (footprint : loopFootprint v hi count.after.next = some pitch)
    (hygiene : loopLayoutOK v (.lit 0) before.next pitch = true)
    (child : Summary gs fuel
      ⟨addIndex before.next (mulIndex (.var v) pitch), []⟩ body) :
    Summary gs (fuel + 1) before (.forRangeDown v hi body) where
  out := .forRangeDown v hi child.out
  after := ⟨addIndex before.next (mulIndex hi pitch), []⟩
  records := .mul hi (recordPitch v hi child.records)
  scope := by simp [inlineAt, count.scope, footprint, hygiene, child.scope]
  width := by simp only [mWidth, child.width]

theorem Summary.record_layout {gs fuel before src} (h : Summary gs fuel before src)
    (v : String) (hi : GExpr)
    (bound : (FormalRV.QParam.ExprBounds.upperBound v hi h.records).isSome = true) :
    recordLayoutOK v hi h.out = true := by
  simpa only [recordLayoutOK, h.width] using bound

#verify_clean Summary.local
#verify_clean Summary.app
#verify_clean Summary.call
#verify_clean Summary.embed
#verify_clean Summary.cond
#verify_clean Summary.ite
#verify_clean Summary.forRange
#verify_clean Summary.forRangeH
#verify_clean Summary.forRangeDown
#verify_clean Summary.record_layout

end FormalRV.QParamSpecPPM.CitedScopeSummary
