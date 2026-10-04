import FormalRV.QParamSpecPPM.PrimitiveRunPacket
import FormalRV.QParamSpecPPM.ScopedCheckedRunBackward

/-! Unit amplification for primitive packets used in descending loops. The existing
backward contract supplies preservation of past records; contraction does not replace it. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunBackward

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.PrimitiveRunContraction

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
      cfg.measAnc.eval env ae) (hm : cfg.measAnc.eval env ae < dim) :
    ∃ Cs : BaseCom dim,
      Circ.toPPMPending (PendingRun.emptyAt rawBase) c =
        some (.nop, ⟨rotations c, distinct c, rawBase⟩) ∧
      inlineAt pgs tf base am (PendingRun.flush ⟨rotations c, distinct c, rawBase⟩) =
        some (target base c, ScopedRunAllocation.finalBase base (merged c),
          ScopedRunAllocation.finalMap am (merged c)) ∧
      BackwardPacket gs sf cfg st (PrimitiveRunAllocation.after cfg st (merged c)) ae dim env
        (cfg.dataOff.eval env ae) D R (cfg.measAnc.eval env ae)
        (recordStart cfg st env ae) (recordStart cfg st env ae + 3 * preparationCount (merged c))
        c (target base c) (command cfg st env ae dim base c) Cs
        (junk cfg st env ae dim base c) 0 1 1 1 := by
  obtain ⟨S, hp, hs, pk⟩ := ScopedCheckedRunBackward.packet gs sf pgs tf cfg st env ae
    dim D R base rawBase am c hsf htf hc hb hda har hr hrm hm
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D base c hc hb hda
    (har.trans hr) hrm hm
  have hrot := ScopedCheckedRunIntervals.backend_checked c hb
  have hd : ∀ i ∈ items cfg st base c, PrimitiveRotation.depth i.rotation ≤ 3 := by
    intro i hi
    apply (hrot i.rotation ?_).2
    rw [← ScopedRunAllocation.rotations_items cfg base st (merged c)]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hsep : ∀ i ∈ items cfg st base c,
      PrimitiveRotation.ancilla cfg env ae i.site 0 + PrimitiveInterval.preps i.rotation ≤
        PrimitiveRotation.slot cfg i.before env ae 0 := by
    intro i hi
    have hbi := ScopedRunPositions.bounds cfg env ae base st (merged c) i hi
    simp only [ancStart, recordStart] at har hr
    omega
  have hdim := CheckedRunFreshness.check_mono (show D ≤ dim by omega) hc
  have hadmit := checked dim env ae (cfg.dataOff.eval env ae) c hdim
  have hsource : c.toBaseCom ae dim env (cfg.dataOff.eval env ae) = some S :=
    (hadmit.source_uniform gs sf hsf env).symm.trans (pk.source env)
  have hcontract := ContractiveHRegion.of_exact pk.region.toCapsule.to_exact
    (CliffordRunContraction.source_bound hadmit S hsource)
    (fold_bound cfg env ae dim _ hd hl.ready.resources hsep id (fun _ ↦ le_rfl))
    (fold_lipschitz cfg env ae dim _ hd hl.ready.resources hsep id (fun _ _ ↦ le_rfl))
  exact ⟨S, hp, hs, pk.source, pk.allocated, {
    toCapsule := hcontract
    record_floor := pk.region.record_floor
    floor_after_data := pk.region.floor_after_data
    preserves_past := pk.region.preserves_past
    command_preserves_past := pk.region.command_preserves_past }⟩

#verify_clean packet

end FormalRV.QParamSpecPPM.PrimitiveRunBackward
