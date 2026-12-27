import FormalRV.QParamSpecPPM.Capsules.ConditionalFrameClosure
import FormalRV.QParamSpecPPM.Capsules.MeasurementCapsule

/-!
# Retained classical controls for conditional compilation

The conditional junk dephases its guarding record. This is invisible when the record is already
classical, including its correlations with every retained data wire. This module defines that
invariant, `ClassicalAt`, through the dephasing channel; it does not change any compiler or channel
semantics. It proves closure lemmas (`classical_add`, `classical_dephase`,
`recorded_measurement_classical`, `conditional_classical`) and the marginal results
`frameClosed_on_classical`, `conditional_retained_marginal` and `conditional_retained_marginal_of_fresh`.
These theorems do not assert the all-input `FrameClosedOn` contract when a coherent guarding wire is
retained: `unconditional_identity_rejected` shows that without a classical-input invariant even identity
child junk dephases a retained wire.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RetainedConditionalFrame

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.ConditionalCapsule FormalRV.QParamSpecPPM.ConditionalFrameClosure
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.JunkForget
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

/-- The complete density operator is diagonal at a retained classical record. Correlations
with other wires are unrestricted. -/
def ClassicalAt (dim r : Nat) (ρ : DensityMat dim) : Prop := dephaseOn dim r ρ = ρ

theorem classical_of_supported {dim r : Nat} {b : Bool} {ρ : DensityMat dim}
    (h : SuppAt dim r b ρ) : ClassicalAt dim r ρ := by
  cases b
  · simp only [ClassicalAt, dephaseOn, BaseUCom.proj_conjTranspose,
      suppAt_kill_ft h, suppAt_keep h, zero_add]
  · simp only [ClassicalAt, dephaseOn, BaseUCom.proj_conjTranspose,
      suppAt_keep h, suppAt_kill_tf h, add_zero]

theorem classical_add {dim r : Nat} {ρ σ : DensityMat dim}
    (hρ : ClassicalAt dim r ρ) (hσ : ClassicalAt dim r σ) :
    ClassicalAt dim r (ρ + σ) := by
  exact (dephaseOn_additive ρ σ).trans (congrArg₂ (· + ·) hρ hσ)

theorem classical_dephase (dim r : Nat) (ρ : DensityMat dim) :
    ClassicalAt dim r (dephaseOn dim r ρ) := by
  simpa only [dephaseOn, BaseUCom.proj_conjTranspose] using!
    classical_add (classical_of_supported (suppAt_of_proj dim r true ρ))
      (classical_of_supported (suppAt_of_proj dim r false ρ))

/-- The actual source measurement writes a classical record, provided the SSA record is
fresh and disjoint from its measured wire. -/
theorem recorded_measurement_classical (dim q r : Nat) (hr : r < dim) (hqr : q ≠ r)
    (ρ : DensityMat dim) (hρ : SuppAt dim r false ρ) :
    ClassicalAt dim r (c_eval (MeasurementCapsule.command dim q r) ρ) := by
  have ht := suppAt_flip_ft hr (suppAt_proj_other hqr true hρ)
  have hf := suppAt_proj_other hqr false hρ
  simpa only [MeasurementCapsule.command, c_eval, BaseUCom.proj_conjTranspose,
    uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose] using!
    classical_add (classical_of_supported ht) (classical_of_supported hf)

/-- Commands that avoid a record preserve the classical invariant established by measurement. -/
theorem classical_of_fresh {dim r : Nat} (hr : r < dim) (C : BaseCom dim)
    (hfresh : ComFresh r C) {ρ : DensityMat dim} (hρ : ClassicalAt dim r ρ) :
    ClassicalAt dim r (c_eval C ρ) := by
  have hc := junkCommutesWith_dephaseOn hr C hfresh ρ
  exact hc.symm.trans (congrArg (c_eval C) hρ)

/-- A conditional source whose taken branch preserves the guarding projector has a classical
output, even when its input was coherent. This is about the existing `Com.meas` semantics. -/
theorem conditional_classical {dim r : Nat} {Cs : BaseCom dim}
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) (c_eval Cs))
    (ρ : DensityMat dim) :
    ClassicalAt dim r (c_eval (Com.meas r Cs Com.cskip) ρ) := by
  simpa only [c_eval, BaseUCom.proj_conjTranspose] using!
    classical_add
      (classical_of_supported (support_of_local hlocal (suppAt_of_proj dim r true ρ)))
      (classical_of_supported (suppAt_of_proj dim r false ρ))

/-- Resource locality at the guarding projector prevents conditional junk from changing its
classical branch support. -/
theorem conditionalJ_classical {dim r : Nat} {J : DensityMat dim → DensityMat dim}
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) J) (ρ : DensityMat dim) :
    ClassicalAt dim r (conditionalJ r J ρ) := by
  have ht : SuppAt dim r true
      (J (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true)) := by
    have h := hlocal (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true)
    simpa only [BaseUCom.proj_conjTranspose,
      suppAt_keep (suppAt_of_proj dim r true ρ)] using! h
  exact classical_add (classical_of_supported ht)
    (classical_of_supported (suppAt_of_proj dim r false ρ))

/-- The guarding record may belong to `data`. Only the actual classical input is claimed to
have an unchanged retained marginal; the existing all-input frame contract is not weakened. -/
theorem frameClosed_on_classical {dim r : Nat} {data clean : List Nat}
    {J : DensityMat dim → DensityMat dim}
    (hJ : FrameClosedOn dim data clean J) (hrclean : r ∉ clean)
    {ρ : DensityMat dim} (hclean : CleanOn dim clean ρ) (hclass : ClassicalAt dim r ρ) :
    forgetRest dim (restWires dim data) (conditionalJ r J ρ) =
      forgetRest dim (restWires dim data) ρ := by
  have hp := projected_clean hrclean true hclean
  change forgetRest dim (restWires dim data)
    (J (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true) +
      BaseUCom.proj r dim false * ρ * BaseUCom.proj r dim false) = _
  rw [forgetRest_add, hJ _ hp, ← forgetRest_add]
  exact congrArg (forgetRest dim (restWires dim data))
    (by simpa only [ClassicalAt, dephaseOn, BaseUCom.proj_conjTranspose] using! hclass)

/-- An exact child certificate gives equality of the complete retained marginal for the
actual conditional commands. Only child correctness and structural source freshness are
premises; no enclosing conditional channel equation is supplied. -/
theorem conditional_retained_marginal {dim r : Nat} {data clean : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    (hlower : LowersUpToJunkOn clean Cp Cs J)
    (hframe : FrameClosedOn dim data clean J)
    (hclean : ∀ w ∈ clean, w < dim) (hrclean : r ∉ clean)
    (hfresh : ∀ w ∈ clean, ComFresh w Cs)
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) (c_eval Cs))
    (ρ : DensityMat dim) (hρ : CleanOn dim clean ρ) :
    forgetRest dim (restWires dim data) (c_eval (Com.meas r Cp Com.cskip) ρ) =
      forgetRest dim (restWires dim data) (c_eval (Com.meas r Cs Com.cskip) ρ) := by
  have he := ConditionalCapsule.exact_on hlower
    (fun _ h => projected_clean hrclean true h) hlocal ρ hρ
  rw [he]
  apply frameClosed_on_classical hframe hrclean
  · apply cleanOn_c_eval_of_fresh hclean _ _ hρ
    intro w hw
    exact ⟨fun he => hrclean (he ▸ hw), hfresh w hw, trivial⟩
  · exact conditional_classical hlocal ρ

/-- The usual data-only child needs no separate projector-channel proof: freshness at the
retained control discharges that condition using the existing structural locality theorem. -/
theorem conditional_retained_marginal_of_fresh {dim r : Nat} {data clean : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    (hlower : LowersUpToJunkOn clean Cp Cs J)
    (hframe : FrameClosedOn dim data clean J)
    (hclean : ∀ w ∈ clean, w < dim) (hrclean : r ∉ clean)
    (hfresh : ∀ w ∈ clean, ComFresh w Cs) (hr : r < dim) (hguard : ComFresh r Cs)
    (ρ : DensityMat dim) (hρ : CleanOn dim clean ρ) :
    forgetRest dim (restWires dim data) (c_eval (Com.meas r Cp Com.cskip) ρ) =
      forgetRest dim (restWires dim data) (c_eval (Com.meas r Cs Com.cskip) ρ) := by
  exact conditional_retained_marginal hlower hframe hclean hrclean hfresh
    (resourceLocal_c_eval_of_fresh (BaseUCom.bool_to_matrix true) hr Cs hguard) ρ hρ

/-- Without a classical-input invariant, even identity child junk dephases a retained wire. -/
theorem unconditional_identity_rejected {dim r : Nat} (hr : r < dim) :
    conditionalJ r (id : DensityMat dim → DensityMat dim) ≠ id := by
  have he : conditionalJ r (id : DensityMat dim → DensityMat dim) = dephaseOn dim r := by
    funext ρ
    simp only [conditionalJ, id_eq, dephaseOn, BaseUCom.proj_conjTranspose]
  rw [he]
  exact dephaseOn_ne_id hr

#verify_clean classical_of_supported
#verify_clean classical_add
#verify_clean classical_dephase
#verify_clean recorded_measurement_classical
#verify_clean classical_of_fresh
#verify_clean conditional_classical
#verify_clean conditionalJ_classical
#verify_clean frameClosed_on_classical
#verify_clean conditional_retained_marginal
#verify_clean conditional_retained_marginal_of_fresh
#verify_clean unconditional_identity_rejected

end FormalRV.QParamSpecPPM.RetainedConditionalFrame
