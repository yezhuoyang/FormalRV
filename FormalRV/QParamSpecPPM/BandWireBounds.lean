import FormalRV.QParamSpecPPM.InputLocality

/-! Bounds for the actual parsed band interpreter, including a symbolic stride. These are
support facts only; they do not assert distinct registers, input states, or semantic specs. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BandWireBounds

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem stride_index {a b s k : Nat} (hs : 0 < s) (hk : k < (b-a+s-1)/s) :
    a+s*k < b := by
  have hm := (Nat.le_div_iff_mul_le hs).mp (show k+1 ≤ (b-a+s-1)/s by omega)
  have hpos := Nat.mul_le_mul_left s (show 1 ≤ k+1 by omega)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at hm hpos
  rw [Nat.mul_comm k s] at hm
  omega

theorem range (de : DefEnv) (fuel : Nat) (c : Ctx) (lo hi : SExpr) (w : Nat)
    (hw : w ∈ Band.wires de fuel c (.range .q lo hi)) :
    w < toN (SExpr.evalF de fuel c hi) := by
  have hq : (Space.q == Space.c) = false := rfl
  simp only [Band.wires, hq, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add, List.mem_map, List.mem_range] at hw
  obtain ⟨k,hk,rfl⟩ := hw
  omega

theorem strided (de : DefEnv) (fuel : Nat) (c : Ctx) (lo hi stride : SExpr) (w : Nat)
    (hw : w ∈ Band.wires de fuel c (.strided .q lo hi stride)) :
    w < toN (SExpr.evalF de fuel c hi) := by
  have hq : (Space.q == Space.c) = false := rfl
  simp only [Band.wires, hq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
  split at hw
  · simp at hw
  · rename_i hs
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨k,hk,rfl⟩ := hw
    apply stride_index _ hk
    simpa only [beq_iff_eq, Nat.pos_iff_ne_zero] using hs

#verify_clean stride_index
#verify_clean range
#verify_clean strided

end FormalRV.QParamSpecPPM.BandWireBounds
