import FormalRV.QParamSpecPPM.SpecTransport.PostconditionLocality

/-!
# Clean comparison witnesses for approximate specifications

An approximate source specification need not supply a comparison matrix that is clean on the compiler's
private wires. This module constructs one with the `forgetRest` channel: it resets those wires
(`reset_clean`), preserves every assertion on disjoint wires (`postDisjoint`, `assertionHolds_reset`) and
fixes an already clean actual source output (`reset_fixes`). Its operator-norm amplification is the
computed bound of `resetChain` (`reset_lipschitz`). Consequently the effective resource map
`J ∘ forgetRest` preserves the quantum assertion for every comparison matrix (`clean_comparison`,
`packet_assertion_reset`). The additional factor is explicit; no normalization, positivity or cleanliness
of the original comparison is assumed, and no specification meaning is changed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FormalRV.QParamSpecPPM.CleanApproximationWitness

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.JunkForget FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_bounds mem_pool)
open scoped Matrix.Norms.L2Operator

/-- The same physical reset used by `forgetRest` produces zero support from any matrix. -/
theorem resetAt_lands_clean (dim w : Nat) (hw : w < dim) (σ : DensityMat dim) :
    SuppAt dim w false (c_eval (resetAt dim w) σ) := by
  rw [resetAt, c_eval_meas_X]
  exact suppAt_add (suppAt_flip_tf hw (suppAt_of_proj dim w true σ))
    (suppAt_of_proj dim w false σ)

/-- Later resets preserve a wire already reset, even if the list repeats that wire. -/
theorem reset_preserves_at (dim w : Nat) (hw : w < dim) (W : List Nat)
    (σ : DensityMat dim) (hσ : SuppAt dim w false σ) :
    SuppAt dim w false (forgetRest dim W σ) := by
  induction W generalizing σ with
  | nil => exact hσ
  | cons v W ih =>
    rw [forgetRest_cons]
    apply ih
    by_cases hv : v = w
    · subst v
      exact resetAt_lands_clean dim w hw σ
    · exact suppAt_resetAt_other dim v w hv σ hσ

/-- Every listed in-range private wire is clean after the existing reset chain. -/
theorem reset_clean (dim : Nat) (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (σ : DensityMat dim) : CleanOn dim W (forgetRest dim W σ) := by
  induction W generalizing σ with
  | nil => exact cleanOn_nil _
  | cons w W ih =>
    rw [forgetRest_cons]
    exact cleanOn_cons
      (reset_preserves_at dim w (hW w (by simp)) W _
        (resetAt_lands_clean dim w (hW w (by simp)) σ))
      (ih (fun v hv ↦ hW v (List.mem_cons_of_mem w hv)) _)

/-- Resetting a clean comparison changes nothing. No list-distinctness premise is needed. -/
theorem reset_fixes (dim : Nat) (W : List Nat) (σ : DensityMat dim)
    (hσ : CleanOn dim W σ) : forgetRest dim W σ = σ := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [forgetRest_cons, resetAt_clean dim w σ (hσ w (by simp))]
    exact ih (fun v hv ↦ hσ v (List.mem_cons_of_mem w hv))

/-- Resetting wires that are subsequently forgotten leaves the retained marginal unchanged. -/
theorem reset_absorbed (dim : Nat) (rs W : List Nat) (hW : ∀ w ∈ W, w ∈ rs)
    (σ : DensityMat dim) :
    forgetRest dim rs (forgetRest dim W σ) = forgetRest dim rs σ := by
  induction W generalizing σ with
  | nil => rfl
  | cons w W ih =>
    rw [forgetRest_cons, ih (fun v hv ↦ hW v (List.mem_cons_of_mem w hv))]
    exact QuarterFrameClosure.forgetRest_recorded_measure dim w w rs
      (hW w (by simp)) (hW w (by simp)) σ

/-- The amplification is computed from the existing executable reset command. -/
theorem reset_lipschitz (dim : Nat) (W : List Nat) (σ τ : DensityMat dim) :
    ‖forgetRest dim W σ - forgetRest dim W τ‖ ≤
      ExactChannelBounds.factor (resetChain dim W) * ‖σ - τ‖ :=
  ExactChannelBounds.channel_lipschitz (resetChain dim W) σ τ

theorem reset_resource_local (dim : Nat) (W : List Nat) (P : Square dim)
    (hP : ∀ w ∈ W, CommutesAt P w) : ResourceLocal P (forgetRest dim W) := by
  apply resourceLocal_c_eval
  induction W with
  | nil => trivial
  | cons w W ih =>
    have hw := hP w (by simp)
    exact ⟨⟨(hw.proj true).symm, (hw.proj false).symm,
      by simpa only [ComCommutesOp, uc_eval_X_eq] using! (hw σx).symm, trivial⟩,
      ih (fun v hv ↦ hP v (List.mem_cons_of_mem w hv))⟩

/-- The reset set is explicitly disjoint from the actual interpreted postcondition wires. -/
noncomputable def postDisjoint (de : DefEnv) (fuel : Nat) (c : Ctx)
    (W : List Nat) (post : Assertion) : Prop :=
  match Assertion.asWriter post with
  | some writer => List.Disjoint W (Writer.wires de fuel c writer)
  | none => List.Disjoint W (Ket.wires de fuel c post.ket)

/-- Reset is invisible to either original quantum-assertion interpretation. -/
theorem assertionHolds_reset (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim) (post : Assertion)
    (hdis : postDisjoint de fuel c W post) (σ : DensityMat dim)
    (hpost : assertionHolds de fuel c dim post σ) :
    assertionHolds de fuel c dim post (forgetRest dim W σ) := by
  apply assertionHolds_of_invisible_junk de fuel c dim post (forgetRest dim W) σ hpost
  unfold junkInvisible
  cases hw : Assertion.asWriter post with
  | some writer =>
    apply reset_resource_local
    intro w hwW
    apply PostconditionLocality.writer_proj_commutesAt
    exact List.disjoint_left.mp (by simpa only [postDisjoint, hw] using! hdis) hwW
  | none =>
    apply reset_absorbed
    intro w hwW
    have hn : w ∉ Ket.wires de fuel c post.ket :=
      List.disjoint_left.mp (by simpa only [postDisjoint, hw] using! hdis) hwW
    simp only [restWires, List.mem_filter, List.mem_range]
    exact ⟨hW w hwW, by simpa using! hn⟩

/-- An arbitrary approximation witness can be made clean with an explicitly amplified error. -/
theorem clean_comparison (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim) (post : Assertion)
    (hdis : postDisjoint de fuel c W post) (ρ σ ρin : DensityMat dim) (e : ℝ)
    (hρ : CleanOn dim W ρ) (hpost : assertionHolds de fuel c dim post σ)
    (he : ‖ρ - σ‖ ≤ e * ‖ρin‖) :
    ∃ τ : DensityMat dim, CleanOn dim W τ ∧ assertionHolds de fuel c dim post τ ∧
      ‖ρ - τ‖ ≤ (ExactChannelBounds.factor (resetChain dim W) * e) * ‖ρin‖ := by
  refine ⟨forgetRest dim W σ, reset_clean dim W hW σ,
    assertionHolds_reset de fuel c dim W hW post hdis σ hpost, ?_⟩
  calc
    ‖ρ - forgetRest dim W σ‖ = ‖forgetRest dim W ρ - forgetRest dim W σ‖ := by
      rw [reset_fixes dim W ρ hρ]
    _ ≤ ExactChannelBounds.factor (resetChain dim W) * ‖ρ - σ‖ :=
      reset_lipschitz dim W ρ σ
    _ ≤ (ExactChannelBounds.factor (resetChain dim W) * e) * ‖ρin‖ := by
      simpa only [mul_assoc] using! mul_le_mul_of_nonneg_left he
        (ExactChannelBounds.factor_nonneg (resetChain dim W))

variable {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
variable {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}

theorem postDisjoint_pool
    (packet : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hwires : PostconditionLocality.postWiresBelow de fuel c D post) :
    postDisjoint de fuel c (pool M lo hi) post := by
  have hD : D ≤ M := packet.record_after.trans (packet.ordered.trans packet.record_before)
  have hp : ∀ w ∈ pool M lo hi, D ≤ w := by
    intro w hw
    rw [mem_pool] at hw
    rcases hw with rfl | hw
    · exact hD
    · exact packet.record_after.trans hw.1
  cases hw : Assertion.asWriter post <;>
    simp only [postDisjoint, PostconditionLocality.postWiresBelow, hw] at hwires ⊢ <;>
    exact List.disjoint_left.mpr (fun w hwp hwd ↦ Nat.not_lt_of_ge (hp w hwp) (hwires w hwd))

/-- The actual source output is already clean, so the compiler discrepancy does not increase
when the resource map first resets its argument. -/
theorem packet_reset_lowering
    (packet : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B) :
    ApproxLowersUpToJunkOn (pool M lo hi) Cp Cs
      (J ∘ forgetRest dim (pool M lo hi)) ε := by
  intro ρ hρ
  simpa only [Function.comp_apply, reset_fixes dim (pool M lo hi) (c_eval Cs ρ)
    (packet.source_preserves lo hi packet.record_after packet.record_before ρ hρ)] using!
      packet.lowering ρ hρ

/-- The effective resource map preserves the postcondition for every comparison matrix;
cleanliness is constructed by reset, rather than requested from the source specification. -/
theorem packet_assertion_reset
    (packet : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hwires : PostconditionLocality.postWiresBelow de fuel c D post)
    (σ : DensityMat dim) (hpost : assertionHolds de fuel c dim post σ) :
    assertionHolds de fuel c dim post ((J ∘ forgetRest dim (pool M lo hi)) σ) := by
  have hW := pool_bounds dim M lo hi packet.record_before packet.syndrome_lt
  have hs := assertionHolds_reset de fuel c dim (pool M lo hi) hW post
    (postDisjoint_pool packet de fuel c post hwires) σ hpost
  apply assertionHolds_of_invisible_junk de fuel c dim post J _ hs
  unfold junkInvisible
  cases hw : Assertion.asWriter post with
  | some writer =>
    apply packet.resource_local
    intro w hwD
    apply PostconditionLocality.writer_proj_commutesAt
    intro hmem
    have hwlt : w < D := (show ∀ w ∈ Writer.wires de fuel c writer, w < D from
      by simpa only [PostconditionLocality.postWiresBelow, hw] using! hwires) w hmem
    omega
  | none =>
    exact packet.frame (Ket.wires de fuel c post.ket)
      (by simpa only [PostconditionLocality.postWiresBelow, hw] using! hwires) _
      (reset_clean dim (pool M lo hi) hW σ)

theorem packet_reset_lipschitz
    (packet : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (σ τ : DensityMat dim) :
    ‖(J ∘ forgetRest dim (pool M lo hi)) σ - (J ∘ forgetRest dim (pool M lo hi)) τ‖ ≤
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi))) * ‖σ - τ‖ := by
  exact (packet.junk_lipschitz _ _).trans (by
    simpa only [Function.comp_apply, mul_assoc] using! mul_le_mul_of_nonneg_left
      (reset_lipschitz dim (pool M lo hi) σ τ) packet.junk_amp_nonneg)

#verify_clean resetAt_lands_clean
#verify_clean reset_clean
#verify_clean reset_fixes
#verify_clean reset_absorbed
#verify_clean reset_lipschitz
#verify_clean assertionHolds_reset
#verify_clean clean_comparison
#verify_clean packet_reset_lowering
#verify_clean packet_assertion_reset
#verify_clean packet_reset_lipschitz

end FormalRV.QParamSpecPPM.CleanApproximationWitness
