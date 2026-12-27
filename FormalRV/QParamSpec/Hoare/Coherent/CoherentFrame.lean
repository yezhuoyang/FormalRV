import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.KrausForm

/-!
# Spectator correlations in coherent source rows

This module keeps spectator correlations when a coherent source row is used. Resetting already fixed
spectators can be removed from its marginal equation (`resetAt_comm`, `forgetRest_filter_fixed`,
`marginal_pair_retain_spectators`). The two-sided locality rule then transports independent bra and
ket spectator operators through the actual command (`c_eval_pad_product_left`,
`c_eval_pad_product_right`, `marginal_pair_frame_products`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

theorem resetAt_comm (dim w q : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (c_eval (resetAt dim q) ρ) =
      c_eval (resetAt dim q) (c_eval (resetAt dim w) ρ) := by
  by_cases h : w = q
  · subst q; rfl
  · exact c_eval_resetAt_comm_of_avoids (ComAvoids.resetAt q w h) ρ

theorem reset_forget (dim q : Nat) (rs : List Nat) (rho : DensityMat dim) :
    c_eval (resetAt dim q) (forgetRest dim rs rho) =
      forgetRest dim rs (c_eval (resetAt dim q) rho) := by
  induction rs generalizing rho with
  | nil => rfl
  | cons r rs ih =>
    change c_eval (resetAt dim q) (forgetRest dim rs (c_eval (resetAt dim r) rho)) =
      forgetRest dim rs (c_eval (resetAt dim r) (c_eval (resetAt dim q) rho))
    exact (ih (c_eval (resetAt dim r) rho)).trans
      (congrArg (forgetRest dim rs) (resetAt_comm dim q r rho))

theorem forget_comm (dim : Nat) (xs ys : List Nat) (rho : DensityMat dim) :
    forgetRest dim xs (forgetRest dim ys rho) =
      forgetRest dim ys (forgetRest dim xs rho) := by
  induction xs generalizing rho with
  | nil => rfl
  | cons x xs ih =>
    change forgetRest dim xs (c_eval (resetAt dim x) (forgetRest dim ys rho)) =
      forgetRest dim ys (forgetRest dim xs (c_eval (resetAt dim x) rho))
    exact (congrArg (forgetRest dim xs) (reset_forget dim x ys rho)).trans
      (ih (c_eval (resetAt dim x) rho))

/-- Omit resets that already fix the state. Kept resets commute with those omitted resets. -/
theorem forgetRest_filter_fixed (dim : Nat) (rs : List Nat) (keep : Nat → Bool)
    (ρ : DensityMat dim)
    (hfix : ∀ q ∈ rs, keep q = false → c_eval (resetAt dim q) ρ = ρ) :
    forgetRest dim rs ρ = forgetRest dim (rs.filter keep) ρ := by
  induction rs generalizing ρ with
  | nil => rfl
  | cons q rs ih =>
    by_cases hq : keep q = true
    · simp only [List.filter_cons, hq, ite_true, forgetRest_cons]
      apply ih
      intro w hw hk
      rw [resetAt_comm, hfix w (List.mem_cons_of_mem _ hw) hk]
    · have hq' : keep q = false := Bool.eq_false_iff.mpr hq
      rw [forgetRest_cons, hfix q List.mem_cons_self hq']
      simpa only [List.filter_cons, hq', Bool.false_eq_true, ite_false] using!
        ih ρ (fun w hw ↦ hfix w (List.mem_cons_of_mem _ hw))

/-- A local source equation can forget only its released wires. Untouched, initially fixed
spectators are removed from the discard list before any spectator operators are attached. -/
theorem marginal_pair_retain_spectators {dim : Nat} (C : BaseCom dim)
    (rs : List Nat) (keep : Nat → Bool) (ρ σ : DensityMat dim)
    (hlocal : ∀ q ∈ rs, keep q = false → ComAvoids q C)
    (hin : ∀ q ∈ rs, keep q = false → c_eval (resetAt dim q) ρ = ρ)
    (hout : ∀ q ∈ rs, keep q = false → c_eval (resetAt dim q) σ = σ)
    (hrow : forgetRest dim rs (c_eval C ρ) = forgetRest dim rs σ) :
    forgetRest dim (rs.filter keep) (c_eval C ρ) =
      forgetRest dim (rs.filter keep) σ := by
  rw [forgetRest_filter_fixed dim rs keep (c_eval C ρ) (by
    intro q hq hk
    rw [← c_eval_resetAt_comm_of_avoids (hlocal q hq hk), hin q hq hk]),
    forgetRest_filter_fixed dim rs keep σ hout] at hrow
  exact hrow

/-- Independent spectator pads preserve a channel equation, including off-diagonal terms.
The discard channel must also avoid that spectator; tracing it out would invalidate this rule. -/
theorem marginal_pair_frame_pad {dim q : Nat} (C : BaseCom dim) (rs : List Nat)
    (hC : ComAvoids q C) (hrs : ∀ w ∈ rs, w ≠ q)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (ρ σ : DensityMat dim)
    (hrow : forgetRest dim rs (c_eval C ρ) = forgetRest dim rs σ) :
    forgetRest dim rs (c_eval C (pad_u dim q A * ρ * pad_u dim q B)) =
      forgetRest dim rs (pad_u dim q A * σ * pad_u dim q B) := by
  rw [c_eval_pad_two_sided_of_avoids hC]
  change c_eval (resetChain dim rs) _ = c_eval (resetChain dim rs) _
  change c_eval (resetChain dim rs) (c_eval C ρ) = c_eval (resetChain dim rs) σ at hrow
  rw [c_eval_pad_two_sided_of_avoids (ComAvoids.resetChain q rs hrs),
    c_eval_pad_two_sided_of_avoids (ComAvoids.resetChain q rs hrs), hrow]

/-- A product of local spectator operators can be moved through the channel on the left. -/
theorem c_eval_pad_product_left {dim : Nat} (C : BaseCom dim)
    (xs : List (Nat × Matrix (Fin 2) (Fin 2) ℂ))
    (hx : ∀ p ∈ xs, p.1 < dim ∧ ComAvoids p.1 C) (ρ : DensityMat dim) :
    c_eval C ((xs.map (fun p ↦ pad_u dim p.1 p.2)).prod * ρ) =
      (xs.map (fun p ↦ pad_u dim p.1 p.2)).prod * c_eval C ρ := by
  induction xs generalizing ρ with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_mul]
  | cons p xs ih =>
    have hp := hx p List.mem_cons_self
    have step (σ : DensityMat dim) := c_eval_pad_two_sided_of_avoids hp.2 p.2 1 σ
    simp only [pad_u_one hp.1, Matrix.mul_one] at step
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, step]
    rw [ih (fun a ha ↦ hx a (List.mem_cons_of_mem _ ha))]

/-- The bra-side spectator product is independent of the ket-side product. -/
theorem c_eval_pad_product_right {dim : Nat} (C : BaseCom dim)
    (xs : List (Nat × Matrix (Fin 2) (Fin 2) ℂ))
    (hx : ∀ p ∈ xs, p.1 < dim ∧ ComAvoids p.1 C) (ρ : DensityMat dim) :
    c_eval C (ρ * (xs.map (fun p ↦ pad_u dim p.1 p.2)).prod) =
      c_eval C ρ * (xs.map (fun p ↦ pad_u dim p.1 p.2)).prod := by
  induction xs generalizing ρ with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
  | cons p xs ih =>
    have hp := hx p List.mem_cons_self
    have step (σ : DensityMat dim) := c_eval_pad_two_sided_of_avoids hp.2 1 p.2 σ
    simp only [pad_u_one hp.1, Matrix.one_mul] at step
    simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    rw [ih (fun a ha ↦ hx a (List.mem_cons_of_mem _ ha)), step]

/-- Extend a pair equation by arbitrary finite spectator products on each side. Neither
product needs to be unitary, equal to the other, or diagonal in the computational basis. -/
theorem marginal_pair_frame_products {dim : Nat} (C : BaseCom dim) (rs : List Nat)
    (xs ys : List (Nat × Matrix (Fin 2) (Fin 2) ℂ))
    (hxy : ∀ p ∈ xs ++ ys, p.1 < dim ∧ ComAvoids p.1 C ∧ ∀ w ∈ rs, w ≠ p.1)
    (ρ σ : DensityMat dim)
    (hrow : forgetRest dim rs (c_eval C ρ) = forgetRest dim rs σ) :
    forgetRest dim rs (c_eval C
        ((xs.map (fun p ↦ pad_u dim p.1 p.2)).prod * ρ *
          (ys.map (fun p ↦ pad_u dim p.1 p.2)).prod)) =
      forgetRest dim rs ((xs.map (fun p ↦ pad_u dim p.1 p.2)).prod * σ *
        (ys.map (fun p ↦ pad_u dim p.1 p.2)).prod) := by
  have hx p hp := hxy p (List.mem_append_left ys hp)
  have hy p hp := hxy p (List.mem_append_right xs hp)
  rw [c_eval_pad_product_right C ys (fun p hp ↦ ⟨(hy p hp).1, (hy p hp).2.1⟩),
    c_eval_pad_product_left C xs (fun p hp ↦ ⟨(hx p hp).1, (hx p hp).2.1⟩)]
  change c_eval (resetChain dim rs) _ = c_eval (resetChain dim rs) _
  have hrx : ∀ p ∈ xs, p.1 < dim ∧ ComAvoids p.1 (resetChain dim rs) :=
    fun p hp ↦ ⟨(hx p hp).1, ComAvoids.resetChain p.1 rs (hx p hp).2.2⟩
  have hry : ∀ p ∈ ys, p.1 < dim ∧ ComAvoids p.1 (resetChain dim rs) :=
    fun p hp ↦ ⟨(hy p hp).1, ComAvoids.resetChain p.1 rs (hy p hp).2.2⟩
  rw [c_eval_pad_product_right _ ys hry, c_eval_pad_product_left _ xs hrx,
    c_eval_pad_product_right _ ys hry, c_eval_pad_product_left _ xs hrx]
  exact congrArg (fun τ ↦ (xs.map (fun p ↦ pad_u dim p.1 p.2)).prod * τ *
    (ys.map (fun p ↦ pad_u dim p.1 p.2)).prod) hrow

#verify_clean resetAt_comm
#verify_clean forgetRest_filter_fixed
#verify_clean marginal_pair_retain_spectators
#verify_clean marginal_pair_frame_pad
#verify_clean c_eval_pad_product_left
#verify_clean c_eval_pad_product_right
#verify_clean marginal_pair_frame_products

end FormalRV.QParamSpec.Hoare
