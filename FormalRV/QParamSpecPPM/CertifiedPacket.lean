import FormalRV.QParamSpecPPM.CitedPacketStructure
import FormalRV.QParamSpecPPM.CitedPacketBranch
import FormalRV.QParamSpecPPM.CitedPacketEntryTransport
import FormalRV.QParamSpecPPM.CitedAllocationSummary

/-! A compiler certificate carries semantic and unconditional allocation evidence together.
Structural compilation constructs both proofs in one traversal. Physical admission is needed
only to obtain channels; layout evidence is available even for zero-iteration loops. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedPacket

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc
open ProductionDraft (Context)

structure Certificate (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) where
  packet : CitedPacketDraft.Draft ctx sf tf s0 r0 off src target
  out : QParamPPMAST
  circ : Circ
  width : GExpr
  scope_eq : inlineAt ctx.pgs tf s0.next s0.names target =
    some (out, packet.after.next, packet.after.names)
  allocated : allocCircAt ctx.ab ctx.mb ctx.ma off r0.base r0.cmap out =
    some (circ, packet.records.base, packet.records.cmap)
  width_eq : mWidth out = width

def Certificate.scopeSummary {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) :
    CitedScopeSummary.Summary ctx.pgs tf s0 target :=
  ⟨c.out, c.packet.after, c.width, c.scope_eq, c.width_eq⟩

def Certificate.allocationSummary {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) :
    CitedAllocationSummary.Summary (ctx.cfgAt off) r0 c.out :=
  ⟨c.circ, c.packet.records, c.allocated⟩

def ofSummaries {ctx sf tf s0 r0 off src target}
    (d : CitedPacketDraft.Draft ctx sf tf s0 r0 off src target)
    (s : CitedScopeSummary.Summary ctx.pgs tf s0 target)
    (a : CitedAllocationSummary.Summary (ctx.cfgAt off) r0 s.out)
    (hs : s.after = d.after) (ha : a.after = d.records) :
    Certificate ctx sf tf s0 r0 off src target where
  packet := d
  out := s.out
  circ := a.circ
  width := s.records
  scope_eq := by rw [← hs]; exact s.scope
  allocated := by rw [← ha]; exact a.allocation
  width_eq := s.width

def seq {ctx sf tf s0 r0 off a b ta tb}
    (x : Certificate ctx sf tf s0 r0 off a ta)
    (y : Certificate ctx sf tf x.packet.after x.packet.records off b tb) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off (.seq a b) (.app ta tb) where
  packet := CitedPacketDraft.seq x.packet y.packet
  out := .app x.out y.out
  circ := .seq x.circ y.circ
  width := .add x.width y.width
  scope_eq := (CitedScopeSummary.Summary.app x.scopeSummary y.scopeSummary).scope
  allocated :=
    (CitedAllocationSummary.Summary.app x.allocationSummary y.allocationSummary).allocation
  width_eq := by simp only [mWidth, x.width_eq, y.width_eq]

def ite {ctx sf tf s0 r0 off a b ta tb} (guard : GPred)
    (x : Certificate ctx sf tf s0 r0 off a ta)
    (y : Certificate ctx sf tf ⟨x.packet.after.next, s0.names⟩
      ⟨x.packet.records.base, r0.cmap⟩ off b tb) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off (.ite guard a b) (.ite guard ta tb) where
  packet := CitedPacketDraft.ite guard x.packet y.packet
  out := .ite guard x.out y.out
  circ := .ite guard x.circ y.circ
  width := .add x.width y.width
  scope_eq := (CitedScopeSummary.Summary.ite guard x.scopeSummary y.scopeSummary).scope
  allocated :=
    (CitedAllocationSummary.Summary.ite guard x.allocationSummary y.allocationSummary).allocation
  width_eq := by simp only [mWidth, x.width_eq, y.width_eq]

def callWithEntryBodies
    {ctx sf tf s0 r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (arity : pg.params.length = args.length)
    (c : Certificate ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) where
  packet := CitedPacketDraft.callWithEntryBodies sourceLookup targetLookup c.packet
    scope records sourceBody targetBody
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := by
    subst childScope
    subst target
    exact ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ pg _ targetLookup arity c.scope_eq
  allocated := by subst childRecords; exact c.allocated
  width_eq := c.width_eq

def embed {ctx sf tf s0 r0 off src target} (shift : GExpr)
    (c : Certificate ctx sf tf s0 r0 (.add off shift) src
      (target.substEWithAvoid (shift.freeVars []) [])) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off (.embed shift src) (.embed shift target) where
  packet := CitedPacketDraft.embed shift c.packet
  out := .embed shift c.out
  circ := c.circ
  width := c.width
  scope_eq := (CitedScopeSummary.Summary.embed shift c.scopeSummary).scope
  allocated := c.allocated
  width_eq := c.width_eq

theorem scope_exit {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) :
    c.scopeSummary.after = c.packet.after := rfl

theorem record_exit {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) :
    c.allocationSummary.after = c.packet.records := rfl

#verify_clean ofSummaries
#verify_clean seq
#verify_clean ite
#verify_clean callWithEntryBodies
#verify_clean embed
#verify_clean scope_exit
#verify_clean record_exit

end FormalRV.QParamSpecPPM.CertifiedPacket
