import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProductionCore
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProducedCalls
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRunLoops
import FormalRV.QParamSpecPPM.ScopedPackets.MeasurementPacket
import FormalRV.QParamSpecPPM.ScopedPackets.SingleZMeasurement
import FormalRV.QParamSpecPPM.ScopedPackets.RetainedFramePacket
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramBranches
import FormalRV.QParamSpecPPM.ScopedPackets.SourceSequenceAssociation
import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedAssociation
import FormalRV.QParamSpecPPM.ScopedPackets.ControlledRzTruncation
import FormalRV.QParamSpecPPM.ScopedPackets.CliffordRunPacket

/-!
# Structural packet producer indexed by source and scoped target syntax

This module defines a structural producer indexed by the source and scoped target syntax. Admission, the
inductive `Checked`, contains local syntax checks, parameter hygiene and scalar layout bounds only (with
`loopInside`, `loopAfter`, `rzBounds`, `measurementBounds` and `retainedFrameBounds`). Induction in
`produce` constructs every child quantum packet, including nested calls and loop bodies. Actual
compilation, policy resolution and scoped-output pins are checked at the endpoint; they are not assumed
to commute with substitution or with independently closed source sequences. This is a sound admitted
fragment, not completeness for the whole pending compiler.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedPacketProducer

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged target)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ScopedCallBoundary
open FormalRV.QParamSpecPPM.Junk

def loopInside (st : Cursor) (v : String) (lo hi : GExpr) (out : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth out))), st.cmap⟩

def loopAfter (st : Cursor) (v : String) (lo hi : GExpr) (out : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul (.sub hi lo) (recordPitch v hi (mWidth out))), st.cmap⟩

noncomputable def rzBounds (env : VarEnv) (ae : ArrEnv) (k : GExpr) : Bounds :=
  ⟨RzTruncationPacket.error (k.eval env ae), 1, 1, 1⟩

noncomputable def measurementBounds (dim off : Nat) (env : VarEnv) (ae : ArrEnv)
    (q r : GExpr) : Bounds :=
  let amp := ExactChannelBounds.factor
    (MeasurementCapsule.command dim (off + q.eval env ae) (r.eval env ae))
  ⟨0, amp, amp, 1⟩

noncomputable def retainedFrameBounds (dim off : Nat) (env : VarEnv) (ae : ArrEnv)
    (r : RetainedFramePacket.Recipe) : Bounds :=
  let amp := ExactChannelBounds.factor (r.command dim off env ae)
  ⟨0, amp, amp, 1⟩

/-- There is no constructor accepting a Packet, channel equation, frame law or source spec.
The caller's source specification is used later by the separate transport endpoint. -/
inductive Checked (gs : GadgetEnv) (rawGs : PPMGadgetEnv) :
    Placement → ArrEnv → Nat → Nat → Nat → VarEnv → Cursor → Cursor → Nat → Nat → Nat → Nat →
      Circ → QParamPPMAST → Bounds → Prop where
  | skip {cfg : Placement} {ae : ArrEnv} {dim D : Nat} (sf : Nat) (env : VarEnv) (st : Cursor) (off M r : Nat)
      (hD : D ≤ r) (hr : r ≤ M) (hM : M < dim) :
      Checked gs rawGs cfg ae dim D (sf+1) env st st off M r r .skip .nop Bounds.exact
  | run {cfg : Placement} {ae : ArrEnv} {dim D : Nat} (sf : Nat) (env : VarEnv) (st : Cursor) (base : GExpr) (c : Circ)
      (hf : depth c ≤ sf)
      (hc : RunCertificateProducer.check D env ae (cfg.dataOff.eval env ae) c = true)
      (hb : ScopedCheckedRunIntervals.backendCheck c = true)
      (hda : D ≤ ancStart cfg env ae base)
      (har : ancStart cfg env ae base + preparationCount (merged c) ≤ recordStart cfg st env ae)
      (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
        cfg.measAnc.eval env ae) (hm : cfg.measAnc.eval env ae < dim) :
      Checked gs rawGs cfg ae dim D sf env st (PrimitiveRunAllocation.after cfg st (merged c))
        (cfg.dataOff.eval env ae) (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
        (recordStart cfg st env ae + 3 * preparationCount (merged c)) c (target base c)
        (runBounds gs sf cfg st ae dim env base c)
  | cliffordRun {cfg : Placement} {ae : ArrEnv} {dim D : Nat}
      (sf : Nat) (env : VarEnv) (st : Cursor) (base : GExpr) (c : Circ)
      (hf : depth c ≤ sf)
      (hc : RunCertificateProducer.check D env ae (cfg.dataOff.eval env ae) c = true)
      (hb : ScopedCheckedRunIntervals.backendCheck c = true)
      (ht : CliffordRunContraction.check c = true)
      (hda : D ≤ ancStart cfg env ae base)
      (har : ancStart cfg env ae base + preparationCount (merged c) ≤ recordStart cfg st env ae)
      (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
        cfg.measAnc.eval env ae) (hm : cfg.measAnc.eval env ae < dim) :
      Checked gs rawGs cfg ae dim D sf env st (PrimitiveRunAllocation.after cfg st (merged c))
        (cfg.dataOff.eval env ae) (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
        (recordStart cfg st env ae + 3 * preparationCount (merged c)) c (target base c)
        Bounds.exact
  | rz {cfg : Placement} {ae : ArrEnv} {dim D : Nat} (sf : Nat) (env : VarEnv) (st : Cursor) (M r : Nat) (q k : GExpr)
      (hq : cfg.dataOff.eval env ae + q.eval env ae < D)
      (hD : D ≤ r) (hr : r ≤ M) (hM : M < dim) :
      Checked gs rawGs cfg ae dim D (sf+1) env st st (cfg.dataOff.eval env ae) M r r
        (.Rz q k) .nop (rzBounds env ae k)
  | controlledRz {cfg : Placement} {ae : ArrEnv} {dim D : Nat}
      (sf : Nat) (env : VarEnv) (st : Cursor) (M r : Nat) (q t k : GExpr)
      (hq : cfg.dataOff.eval env ae + q.eval env ae < D)
      (ht : cfg.dataOff.eval env ae + t.eval env ae < D)
      (hqt : q.eval env ae ≠ t.eval env ae)
      (hD : D ≤ r) (hr : r ≤ M) (hM : M < dim) :
      Checked gs rawGs cfg ae dim D (sf+2) env st st (cfg.dataOff.eval env ae) M r r
        (.ctrl q (.Rz t k)) .nop (rzBounds env ae k)
  | seq {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {s0 s1 s2 : Cursor} {off M a b c : Nat}
      {x y : Circ} {tx ty : QParamPPMAST} {bx by' : Bounds}
      (left : Checked gs rawGs cfg ae dim D sf env s0 s1 off M a b x tx bx)
      (right : Checked gs rawGs cfg ae dim D sf env s1 s2 off M b c y ty by') :
      Checked gs rawGs cfg ae dim D (sf+1) env s0 s2 off M a c
        (.seq x y) (.app tx ty) (bx.seq by')
  | retainedFrame {cfg : Placement} {ae : ArrEnv} {dim D : Nat} (sf : Nat) (env : VarEnv) (st : Cursor) (M cursor : Nat)
      (r : RetainedFramePacket.Recipe) (hf : r.depth ≤ sf)
      (hw : r.within D (cfg.dataOff.eval env ae) env ae)
      (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim) :
      Checked gs rawGs cfg ae dim D sf env st st (cfg.dataOff.eval env ae) M
        cursor cursor r.source r.target
        (retainedFrameBounds dim (cfg.dataOff.eval env ae) env ae r)
  | measure {cfg : Placement} {ae : ArrEnv} {dim D : Nat} (sf : Nat) (env : VarEnv) (st : Cursor) (M cursor : Nat) (q r : GExpr)
      (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : r.eval env ae < D)
      (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim) :
      Checked gs rawGs cfg ae dim D (sf+1) env st st (cfg.dataOff.eval env ae) M
        cursor cursor (.measure q r) (.meas q r)
        (measurementBounds dim (cfg.dataOff.eval env ae) env ae q r)
  | printedMeasure {cfg : Placement} {ae : ArrEnv} {dim D : Nat} (sf : Nat) (env : VarEnv) (st : Cursor) (M cursor : Nat) (q r : GExpr)
      (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : r.eval env ae < D)
      (hqr : r.eval env ae ≠ cfg.dataOff.eval env ae + q.eval env ae)
      (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim)
      (hm : cfg.measAnc.eval env ae = M) :
      Checked gs rawGs cfg ae dim D (sf+1) env st st (cfg.dataOff.eval env ae) M
        cursor cursor (.measure q r) (SingleZMeasurement.target q r)
        (measurementBounds dim (cfg.dataOff.eval env ae) env ae q r)
  | ite {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {s0 s1 s2 : Cursor} {off M a b c : Nat}
      {x y : Circ} {tx ty : QParamPPMAST} {bx by' : Bounds} (guard : GPred)
      (left : Checked gs rawGs cfg ae dim D sf env s0 s1 off M a b x tx bx)
      (right : Checked gs rawGs cfg ae dim D sf env ⟨s1.base, s0.cmap⟩ s2
        off M b c y ty by') :
      Checked gs rawGs cfg ae dim D (sf+1) env s0 ⟨s2.base, s0.cmap⟩ off M a c
        (.ite guard x y) (.ite guard tx ty) (if guard.eval env ae then bx else by')
  | forRange {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {st bodyAfter : Cursor} {off M r pitch : Nat}
      {body : Circ} {out : QParamPPMAST} (v : String) (lo hi : GExpr)
      (bodyCirc : Circ) (b : Nat → Bounds)
      (layout : recordLayoutOK v hi out = true)
      (allocation : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
        (loopInside st v lo hi out).base st.cmap out =
          some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
      (hD : D ≤ r) (hr : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
      (child : ∀ k < hi.eval env ae - lo.eval env ae,
        Checked gs rawGs cfg ae dim D sf ((v, lo.eval env ae + k) :: env)
          (loopInside st v lo hi out) bodyAfter off M
          (r + pitch*k) (r + pitch*(k+1)) body out (b k)) :
      Checked gs rawGs cfg ae dim D (sf+1) env st (loopAfter st v lo hi out)
        off M r (r + pitch * (hi.eval env ae - lo.eval env ae))
        (.forRange v lo hi body) (.forRange v lo hi out)
        (Bounds.loop b (hi.eval env ae - lo.eval env ae))
  | forRangeH {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {st bodyAfter : Cursor} {off M r pitch : Nat}
      {body : Circ} {out : QParamPPMAST} (v : String) (lo hi : GExpr)
      (bodyCirc : Circ) (b : Nat → Bounds)
      (layout : recordLayoutOK v hi out = true)
      (allocation : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
        (loopInside st v lo hi out).base st.cmap out =
          some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
      (hD : D ≤ r) (hr : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
      (child : ∀ k < hi.eval env ae - lo.eval env ae,
        Checked gs rawGs cfg ae dim D sf ((v, lo.eval env ae + k) :: env)
          (loopInside st v lo hi out) bodyAfter off M
          (r + pitch*k) (r + pitch*(k+1)) body out (b k)) :
      Checked gs rawGs cfg ae dim D (sf+1) env st (loopAfter st v lo hi out)
        off M r (r + pitch * (hi.eval env ae - lo.eval env ae))
        (.forRangeH v lo hi body) (.forRangeH v lo hi out)
        (Bounds.loop b (hi.eval env ae - lo.eval env ae))
  | call {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {s0 s1 : Cursor} {off M lo hi : Nat}
      {name : String} {g : GadgetDef} {pg : PPMGadget} {out : QParamPPMAST} {b : Bounds}
      (args : List GExpr) (link : ScopedProducedCalls.Linked gs rawGs name args g pg)
      (capture : SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true)
      (calls : SourceScopedSubstitution.forwardCalls gs g.body = true) (hf : depth g.body ≤ sf)
      (child : Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi
        (sourceBody g args) out b) :
      Checked gs rawGs cfg ae dim D (sf+1) env s0 s1 off M lo hi
        (.call name args MapExpr.idM) out b
  | normalize {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {s0 s1 : Cursor} {off M lo hi : Nat}
      {src : Circ} {raw out : QParamPPMAST} {b : Bounds}
      (shape : ScopedCheckedRunLoops.BodySyntax raw out)
      (child : Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi src raw b) :
      Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi src out b
  | reallocate {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {s0 s1 s2 : Cursor} {off M lo hi : Nat}
      {src : Circ} {raw out : QParamPPMAST} {b : Bounds} (c : Circ)
      (oldSyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
        s0.base s0.cmap raw = some (c, s1.base, s1.cmap))
      (newSyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
        s0.base s0.cmap out = some (c, s2.base, s2.cmap))
      (child : Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi src raw b) :
      Checked gs rawGs cfg ae dim D sf env s0 s2 off M lo hi src out b
  | reassociate {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf tf : Nat} {env : VarEnv} {s0 s1 : Cursor} {off M lo hi : Nat}
      {src grouped : Circ} {out : QParamPPMAST} {b : Bounds}
      (shape : SourceSequenceAssociation.Shape grouped src)
      (shapeCheck : shape.check gs sf = true)
      (ground : groundAfter gs tf grouped = true) (fuel : tf ≤ sf)
      (child : Checked gs rawGs cfg ae dim D tf env s0 s1 off M lo hi grouped out b) :
      Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi src out b
  | targetAssociation {cfg : Placement} {ae : ArrEnv} {dim D : Nat} {sf : Nat} {env : VarEnv} {s0 s1 : Cursor} {off M lo hi : Nat}
      {src : Circ} {raw out : QParamPPMAST} {b : Bounds}
      (shape : AllocatedAssociation.Shape raw out)
      (child : Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi src raw b) :
      Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi src out b
  | embed {cfg : Placement} {ae : ArrEnv} {dim D : Nat}
      {sf : Nat} {env : VarEnv} {s0 s1 : Cursor} {off M lo hi : Nat}
      {src : Circ} {out : QParamPPMAST} {b : Bounds} (shift : GExpr)
      (child : Checked gs rawGs { cfg with dataOff := .add cfg.dataOff shift } ae dim D sf env
        s0 s1 (off + shift.eval env ae) M lo hi src out b) :
      Checked gs rawGs cfg ae dim D (sf+1) env s0 s1 off M lo hi
        (.embed shift src) (.embed shift out) b

/-- Every admitted tree produces a packet by reusing the local and structural theorems.
Even a zero-trip loop must provide the unconditional allocator syntax check above. -/
theorem produce {gs : GadgetEnv} {rawGs : PPMGadgetEnv} {cfg : Placement} {ae : ArrEnv}
    {dim D sf : Nat} {env : VarEnv} {s0 s1 : Cursor} {off M lo hi : Nat}
    {src : Circ} {out : QParamPPMAST} {b : Bounds}
    (h : Checked gs rawGs cfg ae dim D sf env s0 s1 off M lo hi src out b) :
    Produced gs sf cfg s0 s1 ae dim env off D M lo hi src out b := by
  induction h with
  | @skip cfg ae dim D sf env st off M r hD hr hM =>
      exact ScopedProductionCore.skip gs sf cfg st ae dim env off D M r hD hr hM
  | @run cfg ae dim D sf env st base c hf hc hb hda har hrm hm =>
      exact ScopedProductionCore.run gs sf cfg st ae dim D env base c hf hc hb hda har hrm hm
  | @cliffordRun cfg ae dim D sf env st base c hf hc hb ht hda har hrm hm =>
      exact CliffordRunPacket.produce gs sf cfg st ae dim D env base c
        hf hc hb ht hda har hrm hm
  | @rz cfg ae dim D sf env st M r q k hq hD hr hM =>
      exact ⟨_, _, _, RzTruncationPacket.packet gs sf cfg st ae dim env D M r q k hq hD hr hM⟩
  | @controlledRz cfg ae dim D sf env st M r q t k hq ht hqt hD hr hM =>
      exact ⟨_, _, _, ControlledRzTruncation.packet gs sf cfg st ae dim env D M r q t k
        hq ht hqt hD hr hM⟩
  | seq _ _ ihx ihy =>
      obtain ⟨Px, Sx, Jx, hx⟩ := ihx
      obtain ⟨Py, Sy, Jy, hy⟩ := ihy
      exact ⟨_, _, _, hx.seq hy⟩
  | embed shift _ ih =>
      obtain ⟨P, S, J, h⟩ := ih
      exact ⟨_, _, _, h.embed shift⟩
  | @retainedFrame cfg ae dim D sf env st M cursor r hf hw hD hc hM =>
      exact ⟨_, _, _, RetainedFramePacket.packet r gs sf cfg st ae dim env D M cursor
        hf hw hD hc hM⟩
  | @measure cfg ae dim D sf env st M cursor q r hq hr hD hc hM =>
      exact ⟨_, _, _, MeasurementPacket.packet gs sf cfg st ae dim env D M cursor
        q r hq hr hD hc hM⟩
  | @printedMeasure cfg ae dim D sf env st M cursor q r hq hr hqr hD hc hM hm =>
      exact ⟨_, _, _, SingleZMeasurement.packet gs sf cfg st ae dim env D M cursor
        q r hq hr hqr hD hc hM hm⟩
  | @ite cfg ae dim D sf env s0 s1 s2 off M a b c x y tx ty bx by' guard _ _ ihx ihy =>
      obtain ⟨Px, Sx, Jx, hx⟩ := ihx
      obtain ⟨Py, Sy, Jy, hy⟩ := ihy
      have hp := hx.ite guard hy
      cases hg : guard.eval env ae <;>
        simp only [hg, Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> exact ⟨_, _, _, hp⟩
  | @forRange cfg ae dim D sf env st after off M r pitch body out v lo hi c b layout allocation hD hr hM _ ih =>
      classical
      let n := hi.eval env ae - lo.eval env ae
      have hchosen : ∀ k : Fin n, ∃ P S : BaseCom dim,
          ∃ J : DensityMat dim → DensityMat dim,
          Packet gs sf cfg (loopInside st v lo hi out) after ae dim
            ((v, lo.eval env ae + k.val) :: env) off D M
            (r + pitch*k.val) (r + pitch*(k.val+1)) body out P S J
            (b k.val).error (b k.val).targetAmp (b k.val).idealAmp (b k.val).junkAmp :=
        fun k ↦ ih k.val k.isLt
      choose P S J hp using hchosen
      let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
      let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
      let K := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
      have hbody : ∀ k < n,
          Packet gs sf cfg (loopInside st v lo hi out) after ae dim
            ((v, lo.eval env ae + k) :: env) off D M
            (r + pitch*k) (r + pitch*(k+1)) body out (F k) (C k) (K k)
            (b k).error (b k).targetAmp (b k).idealAmp (b k).junkAmp := by
        intro k hk
        simpa only [F, C, K, dite_eq_left hk] using! hp ⟨k, hk⟩
      exact ⟨_, _, _, Packet.forRange v lo hi after c r pitch F C K
        (fun k ↦ (b k).error) (fun k ↦ (b k).targetAmp) (fun k ↦ (b k).idealAmp)
        (fun k ↦ (b k).junkAmp) layout allocation hD hr hM hbody⟩
  | @forRangeH cfg ae dim D sf env st after off M r pitch body out v lo hi c b layout allocation hD hr hM _ ih =>
      classical
      let n := hi.eval env ae - lo.eval env ae
      have hchosen : ∀ k : Fin n, ∃ P S : BaseCom dim,
          ∃ J : DensityMat dim → DensityMat dim,
          Packet gs sf cfg (loopInside st v lo hi out) after ae dim
            ((v, lo.eval env ae + k.val) :: env) off D M
            (r + pitch*k.val) (r + pitch*(k.val+1)) body out P S J
            (b k.val).error (b k.val).targetAmp (b k.val).idealAmp (b k.val).junkAmp :=
        fun k ↦ ih k.val k.isLt
      choose P S J hp using hchosen
      let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
      let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
      let K := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
      have hbody : ∀ k < n,
          Packet gs sf cfg (loopInside st v lo hi out) after ae dim
            ((v, lo.eval env ae + k) :: env) off D M
            (r + pitch*k) (r + pitch*(k+1)) body out (F k) (C k) (K k)
            (b k).error (b k).targetAmp (b k).idealAmp (b k).junkAmp := by
        intro k hk
        simpa only [F, C, K, dite_eq_left hk] using! hp ⟨k, hk⟩
      exact ⟨_, _, _, Packet.forRangeH v lo hi after c r pitch F C K
        (fun k ↦ (b k).error) (fun k ↦ (b k).targetAmp) (fun k ↦ (b k).idealAmp)
        (fun k ↦ (b k).junkAmp) layout allocation hD hr hM hbody⟩
  | call args link capture calls hf _ ih =>
      obtain ⟨P, S, J, hp⟩ := ih
      exact ⟨P, S, J, ScopedStructuralCall.packet args link.source_lookup link.forward
        capture calls hf hp⟩
  | normalize shape _ ih =>
      obtain ⟨P, S, J, hp⟩ := ih
      exact ⟨P, S, J, hp.source, shape.allocated hp.allocated, hp.region⟩
  | targetAssociation shape _ ih =>
      obtain ⟨P, S, J, hp⟩ := ih
      exact ⟨P, S, J, hp.source, shape.allocated hp.allocated, hp.region⟩
  | reallocate c oldSyntax newSyntax _ ih =>
      obtain ⟨P, S, J, hp⟩ := ih
      obtain ⟨c', actual, ha, hd, he⟩ := hp.allocated
      have hc : c = c' := (Prod.mk.inj (Option.some.inj (oldSyntax.symm.trans ha))).1
      subst c'
      exact ⟨P, S, J, hp.source, ⟨c, actual, newSyntax, hd, he⟩, hp.region⟩
  | reassociate shape shapeCheck ground fuel _ ih =>
      obtain ⟨P, S, J, hp⟩ := ih
      obtain ⟨C, hc⟩ := SourceSequenceAssociation.packet shape shapeCheck ground fuel hp
      exact ⟨P, C, J, hc⟩

#verify_clean produce

end FormalRV.QParamSpecPPM.ScopedPacketProducer
