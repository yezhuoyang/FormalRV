import FormalRV.Compile.System.Physical.SystemZeroSpace
import FormalRV.Compile.System.Physical.SystemPhysicalChannels
import FormalRV.Compile.System.Physical.SystemPrimitiveChannels

/-! Full-arena initialization from finite wire coverage. The physical reset channel is the
same one used by SysProg execution. Order and repetition do not affect this quantum law;
allocation ownership, latency and bandwidth still require separate machine admission. -/
namespace FormalRV.Compile.SystemResetCoverage

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.QParamSpec.Hoare
open SystemPhysicalInstrument SystemZeroSpace PreparationExecution

/-- A local Kraus interface transports both-sided fixed-state obligations. -/
theorem kraus_fixed {dim : Nat} (P Q : Square dim) (ks : List (Square dim))
    (hp : Pᴴ = P) (hq : Qᴴ = Q) (intertwines : ∀ K ∈ ks, Q * K = K * P)
    (ρ : DensityMat dim) (left : P * ρ = ρ) (right : ρ * P = ρ) :
    Q * krausApply ks ρ = krausApply ks ρ ∧
      krausApply ks ρ * Q = krausApply ks ρ := by
  induction ks with
  | nil => simp [krausApply_nil]
  | cons K ks ih =>
    have hk := intertwines K (by simp)
    have adj := congrArg Matrix.conjTranspose hk
    simp only [Matrix.conjTranspose_mul, hp, hq] at adj
    have tail := ih (fun L member ↦ intertwines L (by simp [member]))
    constructor
    · rw [krausApply_cons, Matrix.mul_add, tail.1]
      congr 1
      calc
        Q * (K * ρ * Kᴴ) = (Q * K) * ρ * Kᴴ := by simp only [Matrix.mul_assoc]
        _ = K * ρ * Kᴴ := by rw [hk, Matrix.mul_assoc K P ρ, left]
    · rw [krausApply_cons, Matrix.add_mul, tail.2]
      congr 1
      calc
        K * ρ * Kᴴ * Q = K * (ρ * (Kᴴ * Q)) := by simp only [Matrix.mul_assoc]
        _ = K * ρ * Kᴴ := by rw [adj, ← Matrix.mul_assoc ρ P, right, Matrix.mul_assoc]

theorem local_reset_fixed (old : Fin 2) :
    σz * CanonicalPaddedOperator.reset (EncoderZeroState.state 1) old =
      CanonicalPaddedOperator.reset (EncoderZeroState.state 1) old := by
  ext i j
  fin_cases i <;> fin_cases j <;> fin_cases old <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, σz, CanonicalPaddedOperator.reset,
      EncoderZeroState.state, Pi.single_apply]

theorem reset_fixed {width : Nat} (q : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Z q * resetAt q ρ = resetAt q ρ ∧ resetAt q ρ * Z q = resetAt q ρ := by
  apply kraus_fixed 1 (Z q) _ (by simp)
    (SignedPauliMatrix.opsMat_hermitian _ _)
  · intro K member
    obtain ⟨L, inside, rfl⟩ := List.mem_map.mp member
    simp only [resetTerms, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    all_goals
      rw [Z, CanonicalInjectionAxes.axis, CanonicalInjectionAxes.localAxis,
        pad_u_mul_pad_u, local_reset_fixed, Matrix.mul_one]
  · simp
  · simp

theorem reset_preserves {width : Nat} (q i : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (left : Z i * ρ = ρ) (right : ρ * Z i = ρ) :
    Z i * resetAt q ρ = resetAt q ρ ∧ resetAt q ρ * Z i = resetAt q ρ := by
  by_cases same : i = q
  · subst i; exact reset_fixed q ρ
  apply kraus_fixed (Z i) (Z i) _ (SignedPauliMatrix.opsMat_hermitian _ _)
    (SignedPauliMatrix.opsMat_hermitian _ _) _ ρ left right
  intro K member
  obtain ⟨L, _, rfl⟩ := List.mem_map.mp member
  exact SystemPrimitiveChannels.axis_pad_comm width i q .z same L

theorem resets_preserve {width : Nat} (qs : List (Fin width)) (i : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (left : Z i * ρ = ρ) (right : ρ * Z i = ρ) :
    Z i * resetWires qs ρ = resetWires qs ρ ∧
      resetWires qs ρ * Z i = resetWires qs ρ := by
  induction qs generalizing ρ with
  | nil => exact ⟨left, right⟩
  | cons q qs ih =>
    have fixed := reset_preserves q i ρ left right
    exact ih _ fixed.1 fixed.2

theorem resets_fixed {width : Nat} (qs : List (Fin width)) (i : Fin width)
    (member : i ∈ qs) (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Z i * resetWires qs ρ = resetWires qs ρ ∧
      resetWires qs ρ * Z i = resetWires qs ρ := by
  induction qs generalizing ρ with
  | nil => simp at member
  | cons q qs ih =>
    rcases List.mem_cons.mp member with rfl | inside
    · have fixed := reset_fixed i ρ
      exact resets_preserve qs i _ fixed.1 fixed.2
    · exact ih inside (resetAt q ρ)

/-- Resetting every declared wire erases all initial correlations and preserves input mass. -/
theorem complete {width : Nat} (qs : List (Fin width)) (covers : ∀ q, q ∈ qs)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    resetWires qs ρ = trace ρ • pureDensity (EncoderZeroState.state width) := by
  have fixed := fun q ↦ resets_fixed qs q (covers q) ρ
  have result := characterized (resetWires qs ρ) (fun q ↦ (fixed q).1) (fun q ↦ (fixed q).2)
  rwa [SystemPhysicalChannels.resets_trace] at result

def covers {width : Nat} (qs : List (Fin width)) : Bool :=
  (List.finRange width).all (fun q ↦ decide (q ∈ qs))

theorem covers_sound {width : Nat} (qs : List (Fin width)) (checked : covers qs = true) :
    ∀ q, q ∈ qs := by
  intro q
  exact of_decide_eq_true (List.all_eq_true.mp checked q (List.mem_finRange q))

theorem checked {width : Nat} (qs : List (Fin width)) (accepted : covers qs = true)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    resetWires qs ρ = trace ρ • pureDensity (EncoderZeroState.state width) :=
  complete qs (covers_sound qs accepted) ρ

#verify_clean kraus_fixed
#verify_clean local_reset_fixed
#verify_clean reset_fixed
#verify_clean reset_preserves
#verify_clean resets_preserve
#verify_clean resets_fixed
#verify_clean complete
#verify_clean covers_sound
#verify_clean checked

end FormalRV.Compile.SystemResetCoverage
