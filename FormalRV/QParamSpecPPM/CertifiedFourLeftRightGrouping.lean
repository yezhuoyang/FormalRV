import FormalRV.QParamSpecPPM.CertifiedPacket

/-! The printed MCP body flattens four source statements into a right-associated target.
All four child executions, allocation exits and complete quantitative bounds are retained. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation CitedCallSemantics
open ScopedProductionCore (Bounds)

theorem CitedCallPacket.Packet.seqFourLeftRight
    {gs pgs sf tf cfg s0 s1 s2 s3 s4 r0 r1 r2 r3 r4 ae dim env off D M lo m1 m2 m3 hi}
    {a b c d ta tb tc td P1 P2 P3 P4 S1 S2 S3 S4 J1 J2 J3 J4 b1 b2 b3 b4}
    (x : CitedCallPacket.Packet gs pgs sf (tf + 2) cfg s0 s1 r0 r1 ae dim env
      off D M lo m1 a ta P1 S1 J1 b1)
    (y : CitedCallPacket.Packet gs pgs sf (tf + 1) cfg s1 s2 r1 r2 ae dim env
      off D M m1 m2 b tb P2 S2 J2 b2)
    (z : CitedCallPacket.Packet gs pgs (sf + 1) tf cfg s2 s3 r2 r3 ae dim env
      off D M m2 m3 c tc P3 S3 J3 b3)
    (w : CitedCallPacket.Packet gs pgs (sf + 2) tf cfg s3 s4 r3 r4 ae dim env
      off D M m3 hi d td P4 S4 J4 b4) :
    CitedCallPacket.Packet gs pgs (sf + 3) (tf + 3) cfg s0 s4 r0 r4 ae dim env
      off D M lo hi (.seq (.seq (.seq a b) c) d) (.app ta (.app tb (.app tc td)))
      (Com.useq P1 (Com.useq P2 (Com.useq P3 P4)))
      (Com.useq (Com.useq (Com.useq S1 S2) S3) S4)
      (J4 ∘ (J3 ∘ (J2 ∘ J1))) (((b1.seq b2).seq b3).seq b4) := by
  refine ⟨((x.source.seq y.source).seq z.source).seq w.source,
    x.target.app (y.target.app (z.target.app w.target)), ?_⟩
  have h := ((x.region.seq y.region).seq z.region).seq w.region
  exact { h with
    lowering := h.lowering
    command_preserves := h.command_preserves
    target_bound := h.target_bound }

def CitedPacketDraft.seqFourLeftRight {ctx sf tf s0 r0 off a b c d ta tb tc td}
    (x : CitedPacketDraft.Draft ctx sf (tf + 2) s0 r0 off a ta)
    (y : CitedPacketDraft.Draft ctx sf (tf + 1) x.after x.records off b tb)
    (z : CitedPacketDraft.Draft ctx (sf + 1) tf y.after y.records off c tc)
    (w : CitedPacketDraft.Draft ctx (sf + 2) tf z.after z.records off d td) :
    CitedPacketDraft.Draft ctx (sf + 3) (tf + 3) s0 r0 off
      (.seq (.seq (.seq a b) c) d) (.app ta (.app tb (.app tc td))) where
  after := w.after
  records := w.records
  lo := x.lo
  hi := w.hi
  bounds env := (((x.bounds env).seq (y.bounds env)).seq (z.bounds env)).seq (w.bounds env)
  conditions env := x.conditions env ∧ y.conditions env ∧ z.conditions env ∧
    w.conditions env ∧ x.hi env = y.lo env ∧ y.hi env = z.lo env ∧ z.hi env = w.lo env
  isExact := ((x.isExact && y.isExact) && z.isExact) && w.isExact
  error_zero h env := by
    obtain ⟨hxyz, hw⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hxy, hz⟩ := Bool.and_eq_true_iff.mp hxyz
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hxy
    exact Bounds.seq_error_zero _ _
      (Bounds.seq_error_zero _ _
        (Bounds.seq_error_zero _ _ (x.error_zero hx env) (y.error_zero hy env))
        (z.error_zero hz env)) (w.error_zero hw env)
  produced env h := by
    obtain ⟨hx, hy, hz, hw, hxy, hyz, hzw⟩ := h
    obtain ⟨P1, S1, J1, px⟩ := x.produced env hx
    obtain ⟨P2, S2, J2, py⟩ := y.produced env hy
    obtain ⟨P3, S3, J3, pz⟩ := z.produced env hz
    obtain ⟨P4, S4, J4, pw⟩ := w.produced env hw
    rw [hxy] at px
    rw [hyz] at py
    rw [hzw] at pz
    exact ⟨_, _, _, px.seqFourLeftRight py pz pw⟩

def CertifiedPacket.seqFourLeftRight {ctx sf tf s0 r0 off a b c d ta tb tc td}
    (x : CertifiedPacket.Certificate ctx sf (tf + 2) s0 r0 off a ta)
    (y : CertifiedPacket.Certificate ctx sf (tf + 1) x.packet.after x.packet.records off b tb)
    (z : CertifiedPacket.Certificate ctx (sf + 1) tf y.packet.after y.packet.records off c tc)
    (w : CertifiedPacket.Certificate ctx (sf + 2) tf z.packet.after z.packet.records off d td) :
    CertifiedPacket.Certificate ctx (sf + 3) (tf + 3) s0 r0 off
      (.seq (.seq (.seq a b) c) d) (.app ta (.app tb (.app tc td))) :=
  CertifiedPacket.ofSummaries
    (CitedPacketDraft.seqFourLeftRight x.packet y.packet z.packet w.packet)
    (x.scopeSummary.app (y.scopeSummary.app (z.scopeSummary.app w.scopeSummary)))
    (x.allocationSummary.app
      (y.allocationSummary.app (z.allocationSummary.app w.allocationSummary))) rfl rfl

#verify_clean CitedCallPacket.Packet.seqFourLeftRight
#verify_clean CitedPacketDraft.seqFourLeftRight
#verify_clean CertifiedPacket.seqFourLeftRight
end FormalRV.QParamSpecPPM
