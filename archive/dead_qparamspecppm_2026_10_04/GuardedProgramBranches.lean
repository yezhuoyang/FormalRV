import FormalRV.QParamSpecPPM.ScopedGuardedPacket
import FormalRV.QParamSpecPPM.ScopedProgramBranches

/-! Parameter branches may contain retained classical controls. Both resource intervals are
reserved, while the actual parameter guard selects the command, retained guards, and error
bound. The local frame responsibility is inherited from the selected proved capsule. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub)

theorem Capsule.envelope {dim D M a b : Nat} {G : List Nat} {P S : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}
    (h : Capsule dim D M a b G P S J e K L B)
    (lo hi : Nat) (hlo : lo ≤ a) (hhi : b ≤ hi) (hD : D ≤ lo) (hM : hi ≤ M) :
    Capsule dim D M lo hi G P S J e K L B := by
  have narrow : ∀ ρ, CleanOn dim (pool M lo hi) ρ → CleanOn dim (pool M a b) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M lo hi a b hlo hhi) hρ
  exact {
    ordered := hlo.trans (h.ordered.trans hhi)
    record_after := hD
    record_before := hM
    syndrome_lt := h.syndrome_lt
    guards_lt := h.guards_lt
    lowering := fun ρ hρ ↦ h.lowering ρ (narrow ρ hρ)
    source_fresh := h.source_fresh
    commutes := h.commutes
    preserves_future := fun x y hx hy ρ hρ ↦
      h.preserves_future x y (hhi.trans hx) hy ρ hρ
    command_preserves := fun x y hx hy ρ hρ hV ↦
      h.command_preserves x y (hhi.trans hx) hy ρ (narrow ρ hρ) hV
    classical_preserves := h.classical_preserves
    frame := fun data hd ρ hρ hg ↦ h.frame data hd ρ (narrow ρ hρ) hg
    resource_local := h.resource_local
    error_nonneg := h.error_nonneg
    target_amp_nonneg := h.target_amp_nonneg
    ideal_amp_nonneg := h.ideal_amp_nonneg
    junk_amp_nonneg := h.junk_amp_nonneg
    target_bound := fun ρ hρ ↦ h.target_bound ρ (narrow ρ hρ)
    ideal_lipschitz := h.ideal_lipschitz
    junk_lipschitz := h.junk_lipschitz }

theorem Capsule.ite {dim D M a b c : Nat} {G1 G2 : List Nat}
    {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
    {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ} (guard : Bool)
    (ha : Capsule dim D M a b G1 P1 S1 J1 e1 K1 L1 B1)
    (hb : Capsule dim D M b c G2 P2 S2 J2 e2 K2 L2 B2) :
    Capsule dim D M a c (if guard then G1 else G2)
      (if guard then P1 else P2) (if guard then S1 else S2) (if guard then J1 else J2)
      (if guard then e1 else e2) (if guard then K1 else K2)
      (if guard then L1 else L2) (if guard then B1 else B2) := by
  cases guard
  · exact hb.envelope a c ha.ordered (le_refl c) ha.record_after hb.record_before
  · exact ha.envelope a c (le_refl a) hb.ordered ha.record_after hb.record_before

#verify_clean Capsule.envelope
#verify_clean Capsule.ite

end FormalRV.QParamSpecPPM.GuardedRegionComposition

namespace FormalRV.QParamSpecPPM.ScopedGuardedPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation

theorem Packet.ite {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 s2 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M a b c : Nat} {G1 G2 : List Nat}
    {src1 src2 : Circ} {target1 target2 : QParamPPMAST}
    {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
    {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ} (guard : GPred)
    (ha : Packet gs sf cfg s0 s1 ae dim env off D M a b G1
      src1 target1 P1 S1 J1 e1 K1 L1 B1)
    (hb : Packet gs sf cfg ⟨s1.base, s0.cmap⟩ s2 ae dim env off D M b c G2
      src2 target2 P2 S2 J2 e2 K2 L2 B2) :
    Packet gs (sf+1) cfg s0 ⟨s2.base, s0.cmap⟩ ae dim env off D M a c
      (if guard.eval env ae then G1 else G2) (.ite guard src1 src2) (.ite guard target1 target2)
      (if guard.eval env ae then P1 else P2) (if guard.eval env ae then S1 else S2)
      (if guard.eval env ae then J1 else J2) (if guard.eval env ae then e1 else e2)
      (if guard.eval env ae then K1 else K2) (if guard.eval env ae then L1 else L2)
      (if guard.eval env ae then B1 else B2) :=
  ⟨ha.source.ite guard hb.source, ha.allocated.ite guard hb.allocated,
    ha.region.ite (guard.eval env ae) hb.region⟩

#verify_clean Packet.ite

end FormalRV.QParamSpecPPM.ScopedGuardedPacket
