import FormalRV.QParamSpecPPM.CitedSequenceGrouping

/-! Compose four retained stages followed by a run flushed outside their target sequence. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation CitedCallSemantics
open ScopedProductionCore (Bounds)

theorem CitedCallPacket.Packet.seqFourRightSuffix
    {gs pgs sf tf cfg s0 s1 s2 s3 s4 s5 r0 r1 r2 r3 r4 r5 ae dim env off D M}
    {lo m1 m2 m3 m4 hi a b c d e ta tb tc td te P1 P2 P3 P4 P5 S1 S2 S3 S4 S5}
    {J1 J2 J3 J4 J5 b1 b2 b3 b4 b5}
    (x : CitedCallPacket.Packet gs pgs (sf + 3) (tf + 2) cfg s0 s1 r0 r1 ae dim env
      off D M lo m1 a ta P1 S1 J1 b1)
    (y : CitedCallPacket.Packet gs pgs (sf + 2) (tf + 1) cfg s1 s2 r1 r2 ae dim env
      off D M m1 m2 b tb P2 S2 J2 b2)
    (z : CitedCallPacket.Packet gs pgs (sf + 1) tf cfg s2 s3 r2 r3 ae dim env
      off D M m2 m3 c tc P3 S3 J3 b3)
    (w : CitedCallPacket.Packet gs pgs sf tf cfg s3 s4 r3 r4 ae dim env
      off D M m3 m4 d td P4 S4 J4 b4)
    (v : CitedCallPacket.Packet gs pgs sf (tf + 3) cfg s4 s5 r4 r5 ae dim env
      off D M m4 hi e te P5 S5 J5 b5) :
    CitedCallPacket.Packet gs pgs (sf + 4) (tf + 4) cfg s0 s5 r0 r5 ae dim env
      off D M lo hi (.seq a (.seq b (.seq c (.seq d e))))
      (.app (.app ta (.app tb (.app tc td))) te)
      (Com.useq (Com.useq P1 (Com.useq P2 (Com.useq P3 P4))) P5)
      (Com.useq S1 (Com.useq S2 (Com.useq S3 (Com.useq S4 S5))))
      ((((J5 ∘ J4) ∘ J3) ∘ J2) ∘ J1) (b1.seq (b2.seq (b3.seq (b4.seq b5)))) := by
  refine ⟨x.source.seq (y.source.seq (z.source.seq (w.source.seq v.source))),
    (x.target.app (y.target.app (z.target.app w.target))).app v.target, ?_⟩
  have h := x.region.seq (y.region.seq (z.region.seq (w.region.seq v.region)))
  exact { h with
    lowering := h.lowering
    command_preserves := h.command_preserves
    target_bound := h.target_bound }

def CitedPacketDraft.seqFourRightSuffix {ctx sf tf s0 r0 off a b c d e ta tb tc td te}
    (x : CitedPacketDraft.Draft ctx (sf + 3) (tf + 2) s0 r0 off a ta)
    (y : CitedPacketDraft.Draft ctx (sf + 2) (tf + 1) x.after x.records off b tb)
    (z : CitedPacketDraft.Draft ctx (sf + 1) tf y.after y.records off c tc)
    (w : CitedPacketDraft.Draft ctx sf tf z.after z.records off d td)
    (v : CitedPacketDraft.Draft ctx sf (tf + 3) w.after w.records off e te) :
    CitedPacketDraft.Draft ctx (sf + 4) (tf + 4) s0 r0 off
      (.seq a (.seq b (.seq c (.seq d e)))) (.app (.app ta (.app tb (.app tc td))) te) where
  after := v.after
  records := v.records
  lo := x.lo
  hi := v.hi
  bounds env := (x.bounds env).seq
    ((y.bounds env).seq ((z.bounds env).seq ((w.bounds env).seq (v.bounds env))))
  conditions env := x.conditions env ∧ y.conditions env ∧ z.conditions env ∧
    w.conditions env ∧ v.conditions env ∧ x.hi env = y.lo env ∧ y.hi env = z.lo env ∧
    z.hi env = w.lo env ∧ w.hi env = v.lo env
  isExact := x.isExact && (y.isExact && (z.isExact && (w.isExact && v.isExact)))
  error_zero h env := by
    obtain ⟨hx, hyzwv⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hy, hzwv⟩ := Bool.and_eq_true_iff.mp hyzwv
    obtain ⟨hz, hwv⟩ := Bool.and_eq_true_iff.mp hzwv
    obtain ⟨hw, hv⟩ := Bool.and_eq_true_iff.mp hwv
    exact Bounds.seq_error_zero _ _ (x.error_zero hx env)
      (Bounds.seq_error_zero _ _ (y.error_zero hy env)
        (Bounds.seq_error_zero _ _ (z.error_zero hz env)
          (Bounds.seq_error_zero _ _ (w.error_zero hw env) (v.error_zero hv env))))
  produced env h := by
    obtain ⟨hx, hy, hz, hw, hv, hxy, hyz, hzw, hwv⟩ := h
    obtain ⟨P1, S1, J1, px⟩ := x.produced env hx
    obtain ⟨P2, S2, J2, py⟩ := y.produced env hy
    obtain ⟨P3, S3, J3, pz⟩ := z.produced env hz
    obtain ⟨P4, S4, J4, pw⟩ := w.produced env hw
    obtain ⟨P5, S5, J5, pv⟩ := v.produced env hv
    rw [hxy] at px
    rw [hyz] at py
    rw [hzw] at pz
    rw [hwv] at pw
    exact ⟨_, _, _, px.seqFourRightSuffix py pz pw pv⟩

#verify_clean CitedCallPacket.Packet.seqFourRightSuffix
#verify_clean CitedPacketDraft.seqFourRightSuffix

end FormalRV.QParamSpecPPM
