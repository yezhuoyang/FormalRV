import FormalRV.QParamSpecPPM.PrimitiveRunContraction

/-! Unit amplification for the existing checked compiler run, derived from its ordinary
backend admission and scalar allocation intervals. Both signs of T are admitted. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged items command junk target)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.PrimitiveRunContraction

/-- The same checked target and resource map receive unit bounds without a Clifford test. -/
theorem produce (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor) (ae : ArrEnv)
    (dim D : Nat) (env : VarEnv) (base : GExpr) (c : Circ)
    (hf : FormalRV.QParam.depth c ≤ sf)
    (hc : RunCertificateProducer.check D env ae (cfg.dataOff.eval env ae) c = true)
    (hb : ScopedCheckedRunIntervals.backendCheck c = true)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount (merged c) ≤ recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
      cfg.measAnc.eval env ae) (hm : cfg.measAnc.eval env ae < dim) :
    Produced gs sf cfg st (PrimitiveRunAllocation.after cfg st (merged c)) ae dim env
      (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
      (recordStart cfg st env ae + 3 * preparationCount (merged c)) c (target base c)
      Bounds.exact := by
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D base c hc hb hda har hrm hm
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
    simp only [ancStart, recordStart] at har
    omega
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
    (CliffordRunContraction.source_bound hadmit S hs)
    (fold_bound cfg env ae dim _ hd hl.ready.resources hsep id (fun _ ↦ le_rfl))
    (fold_lipschitz cfg env ae dim _ hd hl.ready.resources hsep id (fun _ _ ↦ le_rfl))

#verify_clean produce

/-- A prefix with the produced unit bounds preserves every bound of an approximate suffix.
In particular, the suffix's error is retained without amplification. -/
theorem exact_prefix {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 s2 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M a b c : Nat}
    {src1 src2 : Circ} {target1 target2 : QParamPPMAST} {bounds : Bounds}
    (h1 : Produced gs sf cfg s0 s1 ae dim env off D M a b src1 target1 Bounds.exact)
    (h2 : Produced gs sf cfg s1 s2 ae dim env off D M b c src2 target2 bounds) :
    Produced gs (sf + 1) cfg s0 s2 ae dim env off D M a c
      (.seq src1 src2) (.app target1 target2) bounds := by
  obtain ⟨P1, S1, J1, h1⟩ := h1
  obtain ⟨P2, S2, J2, h2⟩ := h2
  refine ⟨Com.useq P1 P2, Com.useq S1 S2, J2 ∘ J1, ?_⟩
  simpa only [Bounds.exact, mul_zero, zero_add, mul_one] using h1.seq h2

#verify_clean exact_prefix

end FormalRV.QParamSpecPPM.PrimitiveRunPacket
