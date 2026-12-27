import FormalRV.QParamSpecPPM.Capsules.RetainedConditionalFrame

/-!
# Read-only access to retained records

This module defines `ReadOnly`, structural read-only access to a retained record: a measurement node
reads its guard and only its branches can write it. This differs from `ComFresh`, which forbids reads as
well as writes (`ReadOnly.of_fresh`). It proves that read-only commands commute with the record
projectors and dephasing (`ReadOnly.commutesOp`, `ReadOnly.dephase_commutes`) and preserve classicality
(`ReadOnly.preserves_classical`, `conditional_preserves_classical`). The predicate contains no
channel-correctness premise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClassicalRead

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamSpecPPM.RetainedConditionalFrame
open FormalRV.QParamPPM.MeasureResetCore

def ReadOnly {dim : Nat} (r : Nat) : BaseCom dim → Prop
  | .cskip => True
  | .embedU u => BaseUCom.is_fresh r u
  | .useq a b => ReadOnly r a ∧ ReadOnly r b
  | .meas _ a b => ReadOnly r a ∧ ReadOnly r b

theorem ReadOnly.of_fresh {dim r : Nat} {C : BaseCom dim} (h : ComFresh r C) :
    ReadOnly r C := by
  induction C with
  | cskip => trivial
  | embedU => exact h
  | useq a b ha hb => exact ⟨ha h.1, hb h.2⟩
  | meas q a b ha hb => exact ⟨ha h.2.1, hb h.2.2⟩

theorem projectors_commute (dim r q : Nat) (b c : Bool) (hr : r < dim) :
    BaseUCom.proj q dim c * BaseUCom.proj r dim b =
      BaseUCom.proj r dim b * BaseUCom.proj q dim c := by
  by_cases h : r = q
  · subst q
    cases b <;> cases c <;>
      first | rfl | exact (proj_mul_proj_ne dim r true).trans (proj_mul_proj_ne dim r false).symm
                  | exact (proj_mul_proj_ne dim r false).trans (proj_mul_proj_ne dim r true).symm
  · exact proj_comm_pad dim r q c (BaseUCom.bool_to_matrix b) hr h

theorem ReadOnly.commutesOp {dim r : Nat} (hr : r < dim) (b : Bool)
    {C : BaseCom dim} (h : ReadOnly r C) : ComCommutesOp (BaseUCom.proj r dim b) C := by
  induction C with
  | cskip => trivial
  | embedU u => exact (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh r u h _).symm
  | useq a c ha hc => exact ⟨ha h.1, hc h.2⟩
  | meas q a c ha hc =>
      exact ⟨projectors_commute dim r q b true hr, projectors_commute dim r q b false hr,
        ha h.1, hc h.2⟩

theorem ReadOnly.local {dim r : Nat} (hr : r < dim) (b : Bool)
    {C : BaseCom dim} (h : ReadOnly r C) : ResourceLocal (BaseUCom.proj r dim b) (c_eval C) :=
  resourceLocal_c_eval _ C (h.commutesOp hr b)

theorem ReadOnly.dephase_commutes {dim r : Nat} (hr : r < dim)
    {C : BaseCom dim} (h : ReadOnly r C) : JunkCommutesWith (dephaseOn dim r) C := by
  intro ρ
  simp only [dephaseOn, c_eval_add, ← h.local hr true ρ, ← h.local hr false ρ]

theorem ReadOnly.preserves_classical {dim r : Nat} (hr : r < dim)
    {C : BaseCom dim} (h : ReadOnly r C) {ρ : DensityMat dim} (hc : ClassicalAt dim r ρ) :
    ClassicalAt dim r (c_eval C ρ) :=
  (h.dephase_commutes hr ρ).symm.trans (congrArg (c_eval C) hc)

/-- Conditional resource junk commutes with a later command that only reads the guard.
The child's commutation is reused; the enclosing conditional equation is proved here. -/
theorem conditional_commutes {dim r : Nat} (hr : r < dim)
    {J : DensityMat dim → DensityMat dim} {C : BaseCom dim}
    (hJ : JunkCommutesWith J C) (hC : ReadOnly r C) :
    JunkCommutesWith (conditionalJ r J) C := by
  intro ρ
  simp only [conditionalJ, c_eval_add]
  rw [hJ]
  have ht := hC.local hr true ρ
  have hf := hC.local hr false ρ
  simp only [BaseUCom.proj_conjTranspose] at ht hf
  rw [← ht, ← hf]

/-- Projecting any record preserves classicality at every already classical record. -/
theorem projected_classical {dim r q : Nat} (hr : r < dim) (b : Bool)
    {ρ : DensityMat dim} (h : ClassicalAt dim r ρ) :
    ClassicalAt dim r (BaseUCom.proj q dim b * ρ * BaseUCom.proj q dim b) := by
  have ht := projectors_commute dim r q true b hr
  have hf := projectors_commute dim r q false b hr
  have he := dephaseOn_resourceLocal_of_comm (BaseUCom.proj q dim b) ht hf ρ
  change dephaseOn dim r ρ = ρ at h
  simpa only [ClassicalAt, BaseUCom.proj_conjTranspose, h] using! he.symm

theorem conditional_preserves_classical {dim r q : Nat} (hr : r < dim)
    {J : DensityMat dim → DensityMat dim}
    (hJ : ∀ ρ, ClassicalAt dim r ρ → ClassicalAt dim r (J ρ))
    {ρ : DensityMat dim} (h : ClassicalAt dim r ρ) :
    ClassicalAt dim r (conditionalJ q J ρ) :=
  classical_add (hJ _ (projected_classical hr true h)) (projected_classical hr false h)

#verify_clean ReadOnly.of_fresh
#verify_clean projectors_commute
#verify_clean ReadOnly.commutesOp
#verify_clean ReadOnly.local
#verify_clean ReadOnly.dephase_commutes
#verify_clean ReadOnly.preserves_classical
#verify_clean conditional_commutes
#verify_clean projected_classical
#verify_clean conditional_preserves_classical

end FormalRV.QParamSpecPPM.ClassicalRead
