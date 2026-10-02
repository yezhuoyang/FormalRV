import FormalRV.QParamSpecPPM.GuardedRegionComposition
import FormalRV.QParamSpecPPM.CleanApproximationWitness

/-! A structural source invariant for the retained-control frame contract. Source gates avoid
record wires, and ordinary source measurement writes its record using X. Both operations
preserve computational-basis classicality. The check below inspects command constructors;
it does not ask for a whole-program invariant or channel equality. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClassicalExecution

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.JunkForget
open FormalRV.QParamSpecPPM.ClassicalRead FormalRV.QParamSpecPPM.RetainedConditionalFrame
open FormalRV.QParamSpecPPM.GuardedRegionComposition FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpec.QParamSpec.Meaning
open scoped Matrix.Norms.L2Operator

/-- A source bit write is allowed for establishing classicality. In contrast, `ReadOnly`
forbids that write when commuting earlier guard-dependent junk past a suffix. -/
def Safe {dim : Nat} (r : Nat) : BaseCom dim → Prop
  | .cskip => True
  | .embedU u => BaseUCom.is_fresh r u ∨ u = BaseUCom.X r
  | .useq a b => Safe r a ∧ Safe r b
  | .meas _ a b => Safe r a ∧ Safe r b

theorem Safe.of_readOnly {dim r : Nat} {C : BaseCom dim} (h : ReadOnly r C) : Safe r C := by
  induction C with
  | cskip => trivial
  | embedU => exact Or.inl h
  | useq a b ha hb => exact ⟨ha h.1, hb h.2⟩
  | meas q a b ha hb => exact ⟨ha h.1, hb h.2⟩

theorem x_preserves {dim r : Nat} (hr : r < dim) {ρ : DensityMat dim}
    (h : ClassicalAt dim r ρ) : ClassicalAt dim r (c_eval (Com.embedU (BaseUCom.X r)) ρ) := by
  change dephaseOn dim r ρ = ρ at h
  rw [← h]
  have ht := classical_of_supported (suppAt_flip_tf hr (suppAt_of_proj dim r true ρ))
  have hf := classical_of_supported (suppAt_flip_ft hr (suppAt_of_proj dim r false ρ))
  simpa only [c_eval, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose,
    dephaseOn, BaseUCom.proj_conjTranspose, Matrix.mul_add, Matrix.add_mul] using
    classical_add ht hf

theorem Safe.preserves {dim r : Nat} (hr : r < dim) {C : BaseCom dim} (h : Safe r C)
    {ρ : DensityMat dim} (hρ : ClassicalAt dim r ρ) : ClassicalAt dim r (c_eval C ρ) := by
  induction C generalizing ρ with
  | cskip => exact hρ
  | embedU u =>
    rcases h with hf | rfl
    · exact ReadOnly.preserves_classical (C := Com.embedU u) hr hf hρ
    · exact x_preserves hr hρ
  | useq a b ha hb => exact hb h.2 (ha h.1 hρ)
  | meas q a b ha hb =>
    simpa only [c_eval, BaseUCom.proj_conjTranspose] using
      classical_add (ha h.1 (projected_classical hr true hρ))
        (hb h.2 (projected_classical hr false hρ))

/-- Unlike read-only access, writing the ordinary measurement record is valid for this
invariant. Every other record is preserved by the same structural constructor proof. -/
theorem measurement_safe (dim q record r : Nat) :
    Safe r (MeasurementCapsule.command dim q record) := by
  by_cases h : r = record
  · subst record
    exact ⟨Or.inr rfl, trivial⟩
  · exact ⟨Or.inl h, trivial⟩

/-- The complete retained marginal is unchanged by compiler junk at the actual source output.
Only the source's structural record-safety check and initially classical controls are inputs. -/
theorem frame_at_source {dim D M lo hi : Nat} {guards data : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (hd : ∀ w ∈ data, w < D) (hs : ∀ r ∈ guards, Safe r Cs)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool M lo hi) ρ) (hc : ClassicalOn dim guards ρ) :
    forgetRest dim (restWires dim data) (J (c_eval Cs ρ)) =
      forgetRest dim (restWires dim data) (c_eval Cs ρ) :=
  region.frame data hd _
    (region.source_preserves lo hi region.record_after region.record_before ρ hρ)
    (fun r hr ↦ (hs r hr).preserves ((region.guards_lt r hr).trans region.dimension) (hc r hr))

/-- SSA records initially supplied in state zero satisfy the input invariant mechanically. -/
theorem classical_of_clean {dim : Nat} {guards : List Nat} {ρ : DensityMat dim}
    (h : CleanOn dim guards ρ) : ClassicalOn dim guards ρ :=
  fun r hr ↦ classical_of_supported (h r hr)

/-- A bound on the complete retained state, including its classical/data correlations.
The explicit forgetting-channel amplification is essential in the operator norm. -/
theorem retained_error {dim D M lo hi : Nat} {guards data : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (hd : ∀ w ∈ data, w < D) (hs : ∀ r ∈ guards, Safe r Cs)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool M lo hi) ρ) (hc : ClassicalOn dim guards ρ) :
    ‖forgetRest dim (restWires dim data) (c_eval Cp ρ) -
        forgetRest dim (restWires dim data) (c_eval Cs ρ)‖ ≤
      (ExactChannelBounds.factor (resetChain dim (restWires dim data)) * ε) * ‖ρ‖ := by
  rw [← frame_at_source region hd hs ρ hρ hc]
  exact (CleanApproximationWitness.reset_lipschitz dim (restWires dim data) _ _).trans
    (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left (region.lowering ρ hρ)
      (ExactChannelBounds.factor_nonneg (resetChain dim (restWires dim data)))))

#verify_clean Safe.of_readOnly
#verify_clean x_preserves
#verify_clean Safe.preserves
#verify_clean measurement_safe
#verify_clean frame_at_source
#verify_clean classical_of_clean
#verify_clean retained_error

end FormalRV.QParamSpecPPM.ClassicalExecution
