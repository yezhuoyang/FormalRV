import FormalRV.QParamSpecPPM.ApproximateRegionBackward
import FormalRV.QParamSpecPPM.GuardedProductionBounds
import FormalRV.QParamSpecPPM.GuardedProgramBranches

/-! Guarded resource capsules that preserve earlier private intervals as well as later
ones. The same common record floor is maintained through forward and backward sequencing;
record guards, locally applied frames, and approximation bounds retain execution order. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionBackward

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub)
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TResourceComposition
open scoped Matrix.Norms.L2Operator

/-- Earlier private intervals are separate from retained source data: the lower
record floor `R ≤ a` is essential for the actual command's preservation obligation. -/
structure Capsule (dim D R M lo hi : Nat) (guards : List Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε K L B : ℝ) : Prop
    extends GuardedRegionComposition.Capsule dim D M lo hi guards Cp Cs J ε K L B where
  record_floor : R ≤ lo
  floor_after_data : D ≤ R
  preserves_past : ∀ a b, R ≤ a → b ≤ lo → ∀ ρ,
    CleanOn dim (pool M a b) ρ → CleanOn dim (pool M a b) (J ρ)
  command_preserves_past : ∀ a b, R ≤ a → b ≤ lo → ∀ ρ,
    CleanOn dim (pool M lo hi) ρ → CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (c_eval Cp ρ)

/-- Execute the higher interval first, then its adjacent lower interval. The
error recurrence follows execution order, independently of address order. -/
theorem Capsule.seq_backward {dim D R M a b c : Nat}
    {G1 G2 : List Nat} {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
    {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (h1 : Capsule dim D R M b c G1 P1 S1 J1 e1 K1 L1 B1)
    (h2 : Capsule dim D R M a b G2 P2 S2 J2 e2 K2 L2 B2)
    (hread : GuardedRegionComposition.ReadsOnly G1 S2) :
    Capsule dim D R M a c (G1 ++ G2) (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1)
      (L2 * e1 + e2 * K1) (K2 * K1) (L2 * L1) (B2 * B1) := by
  have initial : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M b c) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M a c b c h2.ordered (le_refl c)) hρ
  have low : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M a b) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M a c a b (le_refl a) h1.ordered) hρ
  have delivered : ∀ ρ, CleanOn dim (pool M a c) ρ →
      CleanOn dim (pool M a b) (c_eval P1 ρ) :=
    fun ρ hρ ↦ h1.command_preserves_past a b h2.record_floor (le_refl b)
      ρ (initial ρ hρ) (low ρ hρ)
  refine {
    record_floor := h2.record_floor
    floor_after_data := h2.floor_after_data
    ordered := h2.ordered.trans h1.ordered
    record_after := h2.record_after
    record_before := h1.record_before
    syndrome_lt := h1.syndrome_lt
    guards_lt := fun r hr ↦ (List.mem_append.mp hr).elim (h1.guards_lt r) (h2.guards_lt r)
    lowering := approxLowersUpToJunkOn_useq h1.lowering h2.lowering
      (h1.commutes S2 h2.source_fresh hread) initial delivered h2.error_nonneg
      h2.ideal_amp_nonneg (fun ρ hρ ↦ h1.target_bound ρ (initial ρ hρ))
      h2.ideal_lipschitz
    source_fresh := fun w hw ↦ ⟨h1.source_fresh w hw, h2.source_fresh w hw⟩
    commutes := fun C hf hg ↦ junkCommutesWith_comp
      (h1.commutes C hf (fun r hr ↦ hg r (List.mem_append_left G2 hr)))
      (h2.commutes C hf (fun r hr ↦ hg r (List.mem_append_right G1 hr)))
    classical_preserves := fun r hr ρ hc ↦
      h2.classical_preserves r hr _ (h1.classical_preserves r hr ρ hc)
    preserves_future := fun x y hx hy ρ hρ ↦
      h2.preserves_future x y (h1.ordered.trans hx) hy _
        (h1.preserves_future x y hx hy ρ hρ)
    command_preserves := ?_
    frame := ?_
    resource_local := fun U hu hg ↦ resourceLocal_comp U J1 J2
      (h1.resource_local U hu (fun r hr ↦ hg r (List.mem_append_left G2 hr)))
      (h2.resource_local U hu (fun r hr ↦ hg r (List.mem_append_right G1 hr)))
    error_nonneg := add_nonneg (mul_nonneg h2.ideal_amp_nonneg h1.error_nonneg)
      (mul_nonneg h2.error_nonneg h1.target_amp_nonneg)
    target_amp_nonneg := mul_nonneg h2.target_amp_nonneg h1.target_amp_nonneg
    ideal_amp_nonneg := mul_nonneg h2.ideal_amp_nonneg h1.ideal_amp_nonneg
    junk_amp_nonneg := mul_nonneg h2.junk_amp_nonneg h1.junk_amp_nonneg
    target_bound := ?_
    ideal_lipschitz := ?_
    junk_lipschitz := ?_
    preserves_past := fun x y hx hy ρ hρ ↦ h2.preserves_past x y hx hy _
      (h1.preserves_past x y hx (hy.trans h2.ordered) ρ hρ)
    command_preserves_past := ?_ }
  · intro x y hx hy ρ hρ hV
    exact h2.command_preserves x y (h1.ordered.trans hx) hy _ (delivered ρ hρ)
      (h1.command_preserves x y hx hy ρ (initial ρ hρ) hV)
  · intro data hd ρ hρ hc
    change forgetRest dim (restWires dim data) (J2 (J1 ρ)) = _
    rw [h2.frame data hd _
      (h1.preserves_past a b h2.record_floor (le_refl b) ρ (low ρ hρ))
      (fun r hr ↦ h1.classical_preserves r (h2.guards_lt r hr) ρ
        (hc r (List.mem_append_right G1 hr)))]
    exact h1.frame data hd ρ (initial ρ hρ)
      (fun r hr ↦ hc r (List.mem_append_left G2 hr))
  · intro ρ hρ
    calc
      ‖c_eval (Com.useq P1 P2) ρ‖ ≤ K2 * ‖c_eval P1 ρ‖ :=
        h2.target_bound _ (delivered ρ hρ)
      _ ≤ K2 * (K1 * ‖ρ‖) := mul_le_mul_of_nonneg_left
        (h1.target_bound ρ (initial ρ hρ)) h2.target_amp_nonneg
      _ = (K2 * K1) * ‖ρ‖ := (mul_assoc _ _ _).symm
  · intro σ τ
    have he (ρ : DensityMat dim) :
        (J2 ∘ J1) (c_eval (Com.useq S1 S2) ρ) =
          J2 (c_eval S2 (J1 (c_eval S1 ρ))) := by
      simp only [Function.comp_apply, c_eval_useq]
      rw [h1.commutes S2 h2.source_fresh hread]
    rw [he σ, he τ]
    exact (h2.ideal_lipschitz _ _).trans (by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (h1.ideal_lipschitz σ τ) h2.ideal_amp_nonneg)
  · intro σ τ
    exact (h2.junk_lipschitz (J1 σ) (J1 τ)).trans (by
      simpa only [Function.comp_apply, mul_assoc] using
        mul_le_mul_of_nonneg_left (h1.junk_lipschitz σ τ) h2.junk_amp_nonneg)
  · intro x y hx hy ρ hρ hV
    exact h2.command_preserves_past x y hx hy _ (delivered ρ hρ)
      (h1.command_preserves_past x y hx (hy.trans h2.ordered) ρ (initial ρ hρ) hV)

theorem skip (dim D R M r : Nat) (hD : D ≤ R) (hr : R ≤ r) (hb : r ≤ M) (hM : M < dim) :
    Capsule dim D R M r r [] Com.cskip Com.cskip id 0 1 1 1 :=
  { toCapsule := GuardedRegionComposition.of_plain
      (ApproximateRegionComposition.skip dim D M r (hD.trans hr) hb hM)
    record_floor := hr
    floor_after_data := hD
    preserves_past := fun _ _ _ _ _ hρ ↦ hρ
    command_preserves_past := fun _ _ _ _ _ _ hρ ↦ hρ }


#verify_clean Capsule.seq_backward
#verify_clean skip

end FormalRV.QParamSpecPPM.GuardedRegionBackward
