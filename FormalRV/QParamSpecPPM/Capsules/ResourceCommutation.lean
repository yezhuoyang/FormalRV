import FormalRV.QParamSpecPPM.Capsules.GenericQuarterSupport

/-!
# Resource commutation for commands that avoid gadget resources

This module lifts the resource-local matrix contract of an encapsulated gate to any source command whose
gates and measurement records avoid those resources (`localIn_of_fresh`, `commutes_of_fresh`,
`fresh_foldl`), with `quarter_additive` and `quarter_commutes` for the quarter gadget. This supplies the
composition premise without unfolding the source program's quantum matrices.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceCommutation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.QuarterRotEncapsulation
open Matrix

theorem localIn_of_fresh {dim : Nat} {W : List Nat}
    {J : DensityMat dim → DensityMat dim}
    (hW : ∀ w ∈ W, w < dim)
    (hlocal : ∀ U : Square dim, (∀ w ∈ W, CommutesAt U w) → ResourceLocal U J)
    (C : BaseCom dim) (hfresh : ∀ w ∈ W, ComFresh w C) : JunkLocalIn J C := by
  induction C with
  | cskip => trivial
  | useq a b iha ihb =>
    exact ⟨iha (fun w hw => (hfresh w hw).1), ihb (fun w hw => (hfresh w hw).2)⟩
  | embedU u =>
    apply hlocal
    intro w hw M
    exact (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh w u (hfresh w hw) M).symm
  | meas q a b iha ihb =>
    refine ⟨?_, ?_, iha (fun w hw => (hfresh w hw).2.1),
      ihb (fun w hw => (hfresh w hw).2.2)⟩
    · apply hlocal
      intro w hw M
      exact proj_comm_pad dim w q true M (hW w hw) (hfresh w hw).1
    · apply hlocal
      intro w hw M
      exact proj_comm_pad dim w q false M (hW w hw) (hfresh w hw).1

theorem commutes_of_fresh {dim : Nat} {W : List Nat}
    {J : DensityMat dim → DensityMat dim}
    (hW : ∀ w ∈ W, w < dim) (hadd : JunkAdditive J)
    (hlocal : ∀ U : Square dim, (∀ w ∈ W, CommutesAt U w) → ResourceLocal U J)
    (C : BaseCom dim) (hfresh : ∀ w ∈ W, ComFresh w C) : JunkCommutesWith J C :=
  junkCommutesWith_of_junkLocalIn hadd C (localIn_of_fresh hW hlocal C hfresh)

theorem quarter_additive (dim A rr r0 r1 : Nat) :
    JunkAdditive (qrJunk dim A rr r0 r1) := by
  intro ρ σ
  change mixOn dim r0
    (c_eval (qrJunkCom dim A rr r1) (ρ + σ)) = _
  rw [c_eval_add, mixOn_additive]
  rfl

theorem quarter_commutes {dim A rr r0 r1 : Nat}
    (hW : ∀ w ∈ [A, rr, r0, r1], w < dim) (C : BaseCom dim)
    (hfresh : ∀ w ∈ [A, rr, r0, r1], ComFresh w C) :
    JunkCommutesWith (qrJunk dim A rr r0 r1) C := by
  refine commutes_of_fresh hW (quarter_additive dim A rr r0 r1) ?_ C hfresh
  intro U hU
  exact qrJunk_resourceLocal U (hU A (by simp)) (hU rr (by simp))
    (hU r0 (by simp)) (hU r1 (by simp))

theorem fresh_foldl {dim w : Nat} {α : Type} (xs : List α)
    (F : α → BaseCom dim) (acc : BaseCom dim) (ha : ComFresh w acc)
    (hF : ∀ x ∈ xs, ComFresh w (F x)) :
    ComFresh w (xs.foldl (fun c x => Com.useq c (F x)) acc) := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    exact ih _ ⟨ha, hF x (by simp)⟩ (fun y hy => hF y (List.mem_cons_of_mem x hy))

#verify_clean commutes_of_fresh
#verify_clean quarter_commutes

end FormalRV.QParamSpecPPM.ResourceCommutation
