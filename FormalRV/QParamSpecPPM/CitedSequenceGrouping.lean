import FormalRV.QParamSpecPPM.CitedPacketDraft

/-! Exact composition when a flushed run groups with the following target call.
Source and target recursion limits are indexed separately; no fuel transport is assumed. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation CitedCallSemantics
open ScopedProductionCore (Bounds)

theorem CitedCallPacket.Packet.seqRightLeft
    {gs pgs sf tf cfg s0 s1 s2 s3 r0 r1 r2 r3 ae dim env off D M lo mid1 mid2 hi}
    {a b c ta tb tc P1 P2 P3 S1 S2 S3 J1 J2 J3 b1 b2 b3}
    (x : CitedCallPacket.Packet gs pgs (sf + 1) tf cfg s0 s1 r0 r1 ae dim env
      off D M lo mid1 a ta P1 S1 J1 b1)
    (y : CitedCallPacket.Packet gs pgs sf tf cfg s1 s2 r1 r2 ae dim env
      off D M mid1 mid2 b tb P2 S2 J2 b2)
    (z : CitedCallPacket.Packet gs pgs sf (tf + 1) cfg s2 s3 r2 r3 ae dim env
      off D M mid2 hi c tc P3 S3 J3 b3) :
    CitedCallPacket.Packet gs pgs (sf + 2) (tf + 2) cfg s0 s3 r0 r3 ae dim env
      off D M lo hi (.seq a (.seq b c)) (.app (.app ta tb) tc)
      (Com.useq (Com.useq P1 P2) P3) (Com.useq S1 (Com.useq S2 S3))
      ((J3 ∘ J2) ∘ J1) (b1.seq (b2.seq b3)) := by
  refine ⟨x.source.seq (y.source.seq z.source), (x.target.app y.target).app z.target, ?_⟩
  have h := x.region.seq (y.region.seq z.region)
  exact { h with
    lowering := h.lowering
    command_preserves := h.command_preserves
    target_bound := h.target_bound }

def CitedPacketDraft.seqRightLeft {ctx sf tf s0 r0 off a b c ta tb tc}
    (x : CitedPacketDraft.Draft ctx (sf + 1) tf s0 r0 off a ta)
    (y : CitedPacketDraft.Draft ctx sf tf x.after x.records off b tb)
    (z : CitedPacketDraft.Draft ctx sf (tf + 1) y.after y.records off c tc) :
    CitedPacketDraft.Draft ctx (sf + 2) (tf + 2) s0 r0 off
      (.seq a (.seq b c)) (.app (.app ta tb) tc) where
  after := z.after
  records := z.records
  lo := x.lo
  hi := z.hi
  bounds env := (x.bounds env).seq ((y.bounds env).seq (z.bounds env))
  conditions env := x.conditions env ∧ y.conditions env ∧ z.conditions env ∧
    x.hi env = y.lo env ∧ y.hi env = z.lo env
  isExact := x.isExact && (y.isExact && z.isExact)
  error_zero h env := by
    obtain ⟨hx, hyz⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hy, hz⟩ := Bool.and_eq_true_iff.mp hyz
    exact Bounds.seq_error_zero _ _ (x.error_zero hx env)
      (Bounds.seq_error_zero _ _ (y.error_zero hy env) (z.error_zero hz env))
  produced env h := by
    obtain ⟨hx, hy, hz, hxy, hyz⟩ := h
    obtain ⟨P1, S1, J1, px⟩ := x.produced env hx
    obtain ⟨P2, S2, J2, py⟩ := y.produced env hy
    obtain ⟨P3, S3, J3, pz⟩ := z.produced env hz
    rw [hxy] at px
    rw [hyz] at py
    exact ⟨_, _, _, px.seqRightLeft py pz⟩

#verify_clean CitedCallPacket.Packet.seqRightLeft
#verify_clean CitedPacketDraft.seqRightLeft

end FormalRV.QParamSpecPPM
