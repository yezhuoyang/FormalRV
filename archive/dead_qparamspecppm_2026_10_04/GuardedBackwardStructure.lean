import FormalRV.QParamSpecPPM.GuardedRegionBackward

/-! Forward structure preserves the stronger backward contract. These rules derive earlier
pool preservation; callers supply no new channel or frame equations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionBackward

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub)
open FormalRV.QParamSpecPPM.ClassicalRead FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamSpecPPM.ConditionalFrameClosure
open FormalRV.QParamSpecPPM.RetainedConditionalFrame
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.MeasureResetCore

theorem of_plain {dim D R M lo hi : Nat} {P S : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}
    (h : ApproximateRegionBackward.Capsule dim D R M lo hi P S J e K L B) :
    Capsule dim D R M lo hi [] P S J e K L B :=
  { toCapsule := GuardedRegionComposition.of_plain h.toCapsule
    record_floor := h.record_floor
    floor_after_data := h.floor_after_data
    preserves_past := h.preserves_past
    command_preserves_past := h.command_preserves_past }

theorem Capsule.seq {dim D R M a b c : Nat} {G1 G2 : List Nat}
    {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
    {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (h1 : Capsule dim D R M a b G1 P1 S1 J1 e1 K1 L1 B1)
    (h2 : Capsule dim D R M b c G2 P2 S2 J2 e2 K2 L2 B2)
    (hread : ReadsOnly G1 S2) :
    Capsule dim D R M a c (G1 ++ G2) (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1)
      (L2 * e1 + e2 * K1) (K2 * K1) (L2 * L1) (B2 * B1) := by
  have first : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M a b) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M a c a b le_rfl h2.ordered) hρ
  have second : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M b c) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M a c b c h1.ordered le_rfl) hρ
  refine {
    toCapsule := h1.toCapsule.seq h2.toCapsule hread
    record_floor := h1.record_floor
    floor_after_data := h1.floor_after_data
    preserves_past := fun x y hx hy ρ hρ ↦ h2.preserves_past x y hx
      (hy.trans h1.ordered) _ (h1.preserves_past x y hx hy ρ hρ)
    command_preserves_past := ?_ }
  intro x y hx hy ρ hρ hV
  exact h2.command_preserves_past x y hx (hy.trans h1.ordered) _
    (h1.command_preserves b c le_rfl h2.record_before ρ (first ρ hρ) (second ρ hρ))
    (h1.command_preserves_past x y hx hy ρ (first ρ hρ) hV)

theorem Capsule.cif {dim D R M a b r : Nat} {G : List Nat}
    {P S : BaseCom dim} {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}
    (h : Capsule dim D R M a b G P S J e K L B) (hr : r < D) (hread : ReadOnly r S) :
    Capsule dim D R M a b (r :: G) (Com.meas r P Com.cskip) (Com.meas r S Com.cskip)
      (conditionalJ r J) e (K+1)
      ((B+1) * ExactChannelBounds.factor (Com.meas r S Com.cskip)) (B+1) := by
  refine {
    toCapsule := h.toCapsule.cif_bounded hr hread
    record_floor := h.record_floor
    floor_after_data := h.floor_after_data
    preserves_past := ?_
    command_preserves_past := ?_ }
  · intro x y hx hy ρ hρ
    exact preserves_clean (h.preserves_past x y hx hy)
      (h.toCapsule.pool_excludes hr (h.floor_after_data.trans hx)) hρ
  · intro x y hx hy ρ hρ hV
    have hp := h.toCapsule.pool_excludes (y := b) hr h.record_after
    have hv := h.toCapsule.pool_excludes (y := y) hr (h.floor_after_data.trans hx)
    have ht := h.command_preserves_past x y hx hy _ (projected_clean hp true hρ)
      (projected_clean hv true hV)
    have hf := projected_clean hv false hV
    intro w hw
    simpa only [c_eval, BaseUCom.proj_conjTranspose] using suppAt_add (ht w hw) (hf w hw)

theorem Capsule.envelope {dim D R M a b : Nat} {G : List Nat} {P S : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}
    (h : Capsule dim D R M a b G P S J e K L B)
    (lo hi : Nat) (hlo : lo ≤ a) (hhi : b ≤ hi) (hR : R ≤ lo) (hM : hi ≤ M) :
    Capsule dim D R M lo hi G P S J e K L B :=
  { toCapsule := h.toCapsule.envelope lo hi hlo hhi (h.floor_after_data.trans hR) hM
    record_floor := hR
    floor_after_data := h.floor_after_data
    preserves_past := fun x y hx hy ↦ h.preserves_past x y hx (hy.trans hlo)
    command_preserves_past := fun x y hx hy ρ hρ hV ↦
      h.command_preserves_past x y hx (hy.trans hlo) ρ
        (cleanOn_mono (pool_sub M lo hi a b hlo hhi) hρ) hV }

#verify_clean of_plain
#verify_clean Capsule.seq
#verify_clean Capsule.cif
#verify_clean Capsule.envelope

end FormalRV.QParamSpecPPM.GuardedRegionBackward
