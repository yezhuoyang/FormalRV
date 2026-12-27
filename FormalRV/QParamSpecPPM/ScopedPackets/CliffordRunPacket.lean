import FormalRV.QParamSpecPPM.ScopedPackets.CliffordRunContraction

/-!
# Unit-amplification packet for Clifford compiler runs

This module proves `produce`, a stronger packet for the checked compiler run, from the ordinary layout
conditions and an executable frame-and-quarter-only test.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CliffordRunPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged items command junk target)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.CliffordRunContraction

theorem produce (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor) (ae : ArrEnv)
    (dim D : Nat) (env : VarEnv) (base : GExpr) (c : Circ)
    (hf : FormalRV.QParam.depth c ≤ sf)
    (hc : RunCertificateProducer.check D env ae (cfg.dataOff.eval env ae) c = true)
    (hb : ScopedCheckedRunIntervals.backendCheck c = true)
    (ht : CliffordRunContraction.check c = true)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount (merged c) ≤ recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
      cfg.measAnc.eval env ae) (hm : cfg.measAnc.eval env ae < dim) :
    Produced gs sf cfg st (PrimitiveRunAllocation.after cfg st (merged c)) ae dim env
      (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
      (recordStart cfg st env ae + 3 * preparationCount (merged c)) c (target base c)
      Bounds.exact := by
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D base c hc hb hda har hrm hm
  have hrot : ∀ r ∈ merged c, PrimitiveRotation.depth r ≤ 2 := by
    simpa only [CliffordRunContraction.check, List.all_eq_true, decide_eq_true_eq] using! ht
  have hd : ∀ i ∈ items cfg st base c, PrimitiveRotation.depth i.rotation ≤ 2 := by
    intro i hi
    apply hrot
    rw [← ScopedRunAllocation.rotations_items cfg base st (merged c)]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨S, _, _, pk⟩ := ScopedCheckedRun.packet gs sf [] ((merged c).length + 16)
    cfg st env ae dim D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
    (recordStart cfg st env ae + 3 * preparationCount (merged c)) base (.lit 0) [] c
    (List.range D) hf le_rfl hc hl.ready (by omega) (by omega) hrm hm hl.clean hl.touched
  have hdim := CheckedRunFreshness.check_mono (show D ≤ dim by omega) hc
  have hadmit := RunCertificateProducer.checked dim env ae (cfg.dataOff.eval env ae) c hdim
  have hs : c.toBaseCom ae dim env (cfg.dataOff.eval env ae) = some S :=
    (hadmit.source_uniform gs sf hf env).symm.trans (pk.source env)
  refine ⟨command cfg st env ae dim base c, S, junk cfg st env ae dim base c,
    pk.source, pk.allocated, ?_⟩
  exact ContractiveHRegion.of_exact pk.region.to_exact
    (source_bound hadmit S hs)
    (fold_bound cfg env ae dim _ hd hl.ready.resources id (fun _ ↦ le_rfl))
    (fold_lipschitz cfg env ae dim _ hd hl.ready.resources id (fun _ _ ↦ le_rfl))

#verify_clean produce

end FormalRV.QParamSpecPPM.CliffordRunPacket
