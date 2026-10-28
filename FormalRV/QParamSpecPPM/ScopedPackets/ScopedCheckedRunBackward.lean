import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRunIntervals
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramLoops

/-!
# Checked compact runs for descending loops

This module gives checked compact runs for descending loops. The record floor separates all preparation
ancillas from all private records, and actual item positions then prove preservation of earlier unused
record intervals (`touched_outside_past`, `packet`). No command-preservation or quantum-channel premise is
required.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedRunBackward

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool pool_bounds)
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ExactRunComposition

/-- Preparation sites are below the record floor; every record touched by this run is at
or above its actual initial cursor. This follows from the compact scoper's prefix positions. -/
theorem touched_outside_past (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (base : GExpr) (c : Circ) (R : Nat)
    (ha : ancStart cfg env ae base + preparationCount (merged c) ≤ R) :
    ∀ i ∈ items cfg st base c,
      ∀ w ∈ PrimitiveRotation.touched cfg i.before env ae i.site i.rotation,
        w < R ∨ recordStart cfg st env ae ≤ w := by
  intro i hi w hw
  have hb := ScopedRunPositions.bounds cfg env ae base st (merged c) i hi
  have ht := PrimitiveInterval.touched_bounds cfg i.before env ae i.site i.rotation w hw
  change cfg.ancBase.eval env ae + base.eval env ae + preparationCount (merged c) ≤ R at ha
  change w < R ∨ cfg.mBase.eval env ae + st.base.eval env ae ≤ w
  omega

/-- The existing exact run packet is strengthened using scalar floor admission. The
current ancilla and record bases may contain arbitrary loop/call parameter expressions. -/
theorem packet (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D R : Nat) (base rawBase : GExpr) (am : AMap) (c : Circ)
    (hsf : depth c ≤ sf) (htf : (merged c).length + 16 ≤ tf)
    (hc : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hb : ScopedCheckedRunIntervals.backendCheck c = true)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount (merged c) ≤ R)
    (hr : R ≤ recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
      cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim) :
    ∃ Cs : BaseCom dim,
      Circ.toPPMPending (PendingRun.emptyAt rawBase) c =
        some (.nop, ⟨rotations c, distinct c, rawBase⟩) ∧
      inlineAt pgs tf base am (PendingRun.flush ⟨rotations c, distinct c, rawBase⟩) =
        some (target base c, ScopedRunAllocation.finalBase base (merged c),
          ScopedRunAllocation.finalMap am (merged c)) ∧
      BackwardPacket gs sf cfg st (PrimitiveRunAllocation.after cfg st (merged c)) ae dim env
        (cfg.dataOff.eval env ae) D R (cfg.measAnc.eval env ae)
        (recordStart cfg st env ae) (recordStart cfg st env ae + 3 * preparationCount (merged c))
        c (target base c) (command cfg st env ae dim base c) Cs (junk cfg st env ae dim base c) 0
        (ExactChannelBounds.factor (command cfg st env ae dim base c))
        (runFactor cfg st env ae dim base c * ExactChannelBounds.factor Cs)
        (runFactor cfg st env ae dim base c) := by
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D base c hc hb hda
    (har.trans hr) hrm hm
  obtain ⟨Cs, hp, hs, pk⟩ := ScopedCheckedRun.packet gs sf pgs tf cfg st env ae
    dim D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
    (recordStart cfg st env ae + 3 * preparationCount (merged c)) base rawBase am c
    (List.range D) hsf htf hc hl.ready (by omega) (by omega) hrm hm hl.clean hl.touched
  have hD : D ≤ R := by omega
  have hj : ∀ a b, R ≤ a → b ≤ recordStart cfg st env ae → ∀ ρ,
      CleanOn dim (pool (cfg.measAnc.eval env ae) a b) ρ →
        CleanOn dim (pool (cfg.measAnc.eval env ae) a b) (junk cfg st env ae dim base c ρ) := by
    intro a b ha hb'
    apply PrimitiveRunRegion.fold_preserves _ _ ?_ id (fun _ h ↦ h)
    intro s hs'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs'
    apply PrimitiveRotation.junk_preserves_clean cfg i.before env ae i.site dim i.rotation
      (hl.ready.primitive i hi).2 (hl.ready.resources i hi) _
      (pool_bounds dim _ a b (by omega) hm)
    intro w hw ht
    have hw' := (mem_pool _ _ _ _).mp hw
    have hout := touched_outside_past cfg st env ae base c R har i hi w ht
    have hend := (hl.touched i hi w ht).2
    omega
  refine ⟨Cs, hp, hs, pk.source, pk.allocated, {
    toCapsule := pk.region
    record_floor := hr
    floor_after_data := hD
    preserves_past := hj
    command_preserves_past := ?_ }⟩
  intro a b ha hb' ρ hρ hV
  rw [approxLowersUpToJunkOn_zero_iff.mp pk.region.lowering ρ hρ]
  exact hj a b ha hb' _
    (pk.region.source_preserves a b (hD.trans ha) (by omega) ρ hV)

#verify_clean touched_outside_past
#verify_clean packet

end FormalRV.QParamSpecPPM.ScopedCheckedRunBackward
