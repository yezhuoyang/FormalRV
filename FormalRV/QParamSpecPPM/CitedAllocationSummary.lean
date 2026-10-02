import FormalRV.QParamSpecPPM.CitedScopeSummary

/-! Compositional record-allocation witnesses and their adapter to the existing loop semantics.
The parent reuses child equations; it never runs the allocator over an expanded call tree.
All cursor maps remain explicit, including the incoming maps restored after a branch or loop. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedAllocationSummary

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics

structure Summary (cfg : Placement) (before : Cursor) (src : QParamPPMAST) where
  circ : Circ
  after : Cursor
  allocation : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
    before.base before.cmap src = some (circ, after.base, after.cmap)

def Summary.app {cfg before a b} (x : Summary cfg before a)
    (y : Summary cfg x.after b) : Summary cfg before (.app a b) where
  circ := .seq x.circ y.circ
  after := y.after
  allocation := by simp only [allocCircAt, x.allocation, y.allocation, Option.map_some]

def Summary.embed {cfg before body} (shift : GExpr)
    (child : Summary { cfg with dataOff := .add cfg.dataOff shift } before body) :
    Summary cfg before (.embed shift body) :=
  ⟨child.circ, child.after, child.allocation⟩

def Summary.ite {cfg before a b} (guard : GPred) (x : Summary cfg before a)
    (y : Summary cfg ⟨x.after.base, before.cmap⟩ b) :
    Summary cfg before (.ite guard a b) where
  circ := .ite guard x.circ y.circ
  after := ⟨y.after.base, before.cmap⟩
  allocation := by simp only [allocCircAt, x.allocation, y.allocation, Option.map_some]

def Summary.cond {cfg before body} (guard : CSite) (wire : GExpr)
    (read : AllocatedNormalization.controlWire before guard = some wire)
    (child : Summary cfg before body) : Summary cfg before (.cond guard body) where
  circ := .cif wire child.circ
  after := child.after
  allocation := by
    change (match AllocatedNormalization.controlWire before guard with
      | none => none
      | some w => (allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
          before.base before.cmap body).map
            (fun r : Circ × GExpr × CMap ↦ (Circ.cif w r.1, r.2.1, r.2.2))) = _
    rw [read, child.allocation]
    rfl

def Summary.forRange {cfg before v lo hi body records}
    (width : mWidth body = records)
    (bound : (FormalRV.QParam.ExprBounds.upperBound v hi records).isSome = true)
    (child : Summary cfg
      ⟨.add before.base (.mul (.sub (.var v) lo) (recordPitch v hi records)), before.cmap⟩
      body) : Summary cfg before (.forRange v lo hi body) where
  circ := .forRange v lo hi child.circ
  after := ⟨.add before.base (.mul (.sub hi lo) (recordPitch v hi records)), before.cmap⟩
  allocation := by
    simp only [allocCircAt, recordLayoutOK, width, bound, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, child.allocation, Option.map_some]

def Summary.forRangeH {cfg before v lo hi body records}
    (width : mWidth body = records)
    (bound : (FormalRV.QParam.ExprBounds.upperBound v hi records).isSome = true)
    (child : Summary cfg
      ⟨.add before.base (.mul (.sub (.var v) lo) (recordPitch v hi records)), before.cmap⟩
      body) : Summary cfg before (.forRangeH v lo hi body) where
  circ := .forRangeH v lo hi child.circ
  after := ⟨.add before.base (.mul (.sub hi lo) (recordPitch v hi records)), before.cmap⟩
  allocation := by
    simp only [allocCircAt, recordLayoutOK, width, bound, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, child.allocation, Option.map_some]

def Summary.forRangeDown {cfg before v hi body records}
    (width : mWidth body = records)
    (bound : (FormalRV.QParam.ExprBounds.upperBound v hi records).isSome = true)
    (child : Summary cfg
      ⟨.add before.base (.mul (.var v) (recordPitch v hi records)), before.cmap⟩ body) :
    Summary cfg before (.forRangeDown v hi body) where
  circ := .forRangeDown v hi child.circ
  after := ⟨.add before.base (.mul hi (recordPitch v hi records)), before.cmap⟩
  allocation := by
    simp only [allocCircAt, recordLayoutOK, width, bound, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, child.allocation, Option.map_some]

/-- Build the old loop-layout contract from independent, reusable summaries. The counting
certificate is unconditional, so an invalid body is still refused at zero runtime trips. -/
def loopLayout {gs fuel cfg s0 r0 v lo hi body}
    (count : CitedScopeSummary.Summary gs fuel ⟨.lit 0, []⟩ body) (pitch : GExpr)
    (footprint : loopFootprint v hi count.after.next = some pitch)
    (hygiene : loopLayoutOK v lo s0.next pitch = true)
    (child : CitedScopeSummary.Summary gs fuel
      ⟨addIndex s0.next (mulIndex (loopOrdinal v lo) pitch), []⟩ body)
    (bound : (FormalRV.QParam.ExprBounds.upperBound v hi child.records).isSome = true)
    (allocated : Summary cfg
      ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi child.records)), r0.cmap⟩
      child.out) : LoopLayout gs fuel cfg s0 r0 v lo hi body where
  counted := count.out
  width := count.after.next
  countedNames := count.after.names
  count := count.scope
  pitch := pitch
  footprint := footprint
  hygiene := hygiene
  out := child.out
  bodyScope := child.after
  scope := child.scope
  bodyAfter := allocated.after
  bodyCirc := allocated.circ
  recordLayout := child.record_layout v hi bound
  allocation := by simpa only [child.width] using allocated.allocation

def downLayout {gs fuel cfg s0 r0 v hi body}
    (count : CitedScopeSummary.Summary gs fuel ⟨.lit 0, []⟩ body) (pitch : GExpr)
    (footprint : loopFootprint v hi count.after.next = some pitch)
    (hygiene : loopLayoutOK v (.lit 0) s0.next pitch = true)
    (child : CitedScopeSummary.Summary gs fuel
      ⟨addIndex s0.next (mulIndex (.var v) pitch), []⟩ body)
    (bound : (FormalRV.QParam.ExprBounds.upperBound v hi child.records).isSome = true)
    (allocated : Summary cfg
      ⟨.add r0.base (.mul (.var v) (recordPitch v hi child.records)), r0.cmap⟩
      child.out) : DownLayout gs fuel cfg s0 r0 v hi body where
  counted := count.out
  width := count.after.next
  countedNames := count.after.names
  count := count.scope
  pitch := pitch
  footprint := footprint
  hygiene := hygiene
  out := child.out
  bodyScope := child.after
  scope := child.scope
  bodyAfter := allocated.after
  bodyCirc := allocated.circ
  recordLayout := child.record_layout v hi bound
  allocation := by simpa only [child.width] using allocated.allocation

#verify_clean downLayout

#verify_clean Summary.app
#verify_clean Summary.embed
#verify_clean Summary.ite
#verify_clean Summary.cond
#verify_clean Summary.forRange
#verify_clean Summary.forRangeH
#verify_clean Summary.forRangeDown
#verify_clean loopLayout

end FormalRV.QParamSpecPPM.CitedAllocationSummary
