import FormalRV.Audit.AliceBob.Semantic.Unreduce.UnreduceRow
import FormalRV.Audit.AliceBob.Semantic.Reduce.WindowArith
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2Coherent

/-!
# Coherent `abUnreduce` row: the fields and the trips' labels at the window

The row of `abUnreduce` in `AliceBob.prog` has the binder, `requires`, `assumes` and `ensures` of
Gidney2025's `gUnloop2` row (`row_fields`, `source_fields`); the two rows differ in the gadget's name
and in the `resource` clause. Its geometry, labels, family, writers and wire lists are therefore
Gidney2025's `HoareUnloop2Coherent` (`Layout`, `labU`, `family input`, `family output`,
`input_basis`, `output_basis`, …), used as they are.

What this module proves is what depends on the trips' placement. In `gUnloop2` trip `k` runs the step
at `n = cl+k` on `dlogBase`; here it runs the step at `n = cl` on the window at `dlogBase + 3*k`, with
record base `cb + k*(2*cl-1)`. `valU_succ_testBit` reads one trip on the register's bits (the bits
below the window and above it stay, the `cl+2` bits of the window take the step at `n = cl`), from
`WindowArith.unstep_at_window`. `step_layout` is the step's geometry at the window. `labU_is_step`
identifies Gidney2025's label after `k` trips with the step's input label at the window, and
`labSOut_is_next` the step's output label there with the label after `k+1` trips.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.AliceBob.Semantic.Unreduce

open FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareConstAddCoherent (testBit_div_pow)
open FormalRV.Audit.Gidney2025.HoareLoop2StepCoherent (labS)
open FormalRV.Audit.Gidney2025.HoareUnloop2StepCoherent (labSOut)
open FormalRV.Audit.Gidney2025.HoareUnloop2Coherent
  (loopRow family input output Layout Values valU labU labL_high
   unloop2StepNat_testBit_high unloop2StepNat_testBit_mod)
open FormalRV.Audit.Gidney2025.Loop2Arith (l2thrNat unloop2StepNat thr_lt_of_modulus_lt)
open FormalRV.Audit.AliceBob.Semantic.WindowArith (unstep_at_window)

/-! ## §1 The row -/

qparmspec_def unreduceRow from "FormalRV/Audit/AliceBob/AliceBob.prog" for "abUnreduce"

/-- the row's `assumes` and `ensures` are Gidney2025's `gUnloop2` family at its input and output
writers -/
theorem source_fields :
    unreduceRow.assumes = some { ket := family input } ∧
    unreduceRow.ensures = some { ket := family output } := ⟨rfl, rfl⟩

/-- the row reads as Gidney2025's `gUnloop2` row: the same binder, `requires`, `assumes`, `ensures`,
no record condition and no outcome clause (the gadget's name and the `resource` clause differ) -/
theorem row_fields :
    unreduceRow.binders = loopRow.binders ∧ unreduceRow.requires = loopRow.requires ∧
    unreduceRow.assumes = loopRow.assumes ∧ unreduceRow.ensures = loopRow.ensures ∧
    unreduceRow.given = loopRow.given ∧ unreduceRow.outcomes = loopRow.outcomes :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §2 One trip on the register's bits -/

/-- trip `k` on the register's bits: the `k` bits below the window and the bits above it stay, the
`cl+2` bits of the window take the inverse step at `n = cl` -/
theorem valU_succ_testBit (D cl modulus x0 k : Nat) (hmd : modulus < 2 ^ cl) (j : Nat) :
    (valU D cl modulus x0 (k + 1)).testBit j =
      if j < k then (valU D cl modulus x0 k).testBit j
      else if j < k + (cl + 2) then
        (unloop2StepNat cl modulus (valU D cl modulus x0 k / 2 ^ k % 2 ^ (cl + 2)) cl).testBit (j - k)
      else (valU D cl modulus x0 k).testBit j := by
  have hthr : l2thrNat cl modulus cl < 2 ^ cl := thr_lt_of_modulus_lt cl modulus cl le_rfl hmd
  have hval : valU D cl modulus x0 (k + 1) =
      valU D cl modulus x0 k % 2 ^ k +
        2 ^ k * unloop2StepNat cl modulus (valU D cl modulus x0 k / 2 ^ k) cl := by
    have hw := unstep_at_window cl modulus (valU D cl modulus x0 k) (cl + k) (Nat.le_add_right _ _)
      hmd
    rw [Nat.add_sub_cancel_left] at hw
    exact hw
  rw [hval, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos k))]
  by_cases hj : j < k
  · rw [ite_eq_left hj, ite_eq_left hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · rw [ite_eq_right hj, ite_eq_right hj]
    by_cases hj2 : j < k + (cl + 2)
    · rw [ite_eq_left hj2]
      exact (unloop2StepNat_testBit_mod cl cl modulus _ hthr _ (by omega)).symm
    · rw [ite_eq_right hj2, unloop2StepNat_testBit_high cl cl modulus _ hthr _ (by omega),
        testBit_div_pow]
      congr 1
      omega

/-! ## §3 The trip chain of labels, at the window -/

/-- trip `k`'s geometry, from the loop's: the step at `n = cl` on the window at `dlogBase + 3*k`,
its `2*cl - 1` records inside the loop's band -/
theorem step_layout (dim D cl modulus dlogBase cb k : Nat) (h : Layout dim D cl modulus dlogBase cb)
    (hk : k < D - cl) :
    HoareUnloop2StepCoherent.Layout dim cl cl modulus (dlogBase + 3 * k) (cbAt cl cb k) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hnext := cbAt_in_band D cl cb (k + 1) (by omega)
  have hsucc := cbAt_succ cl cb k
  have hcb : cb ≤ cbAt cl cb k := Nat.le_add_right _ _
  exact ⟨hcl, le_rfl, h.md_lt, by omega, by omega⟩

/-- the loop's label after `k` trips is the step's input label at the window of trip `k`, at its own
spectator bits: the register positions below the window and above it, and the part of the band the
trip does not write, are spectators of the step -/
theorem labU_is_step (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labU D cl modulus dlogBase cb k (z, x0) =
      labS (dlogBase + 3 * k) cl (cbAt cl cb k)
        (bitWord (labU D cl modulus dlogBase cb k (z, x0)) dim)
        (valU D cl modulus x0 k / 2 ^ k % 2 ^ (cl + 2)) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hnext := cbAt_in_band D cl cb (k + 1) (by omega)
  have hsucc := cbAt_succ cl cb k
  have hcb : cb ≤ cbAt cl cb k := Nat.le_add_right _ _
  apply HoareLoop2Coherent.labS_of_facts dim (dlogBase + 3 * k) cl (cbAt cl cb k) _ _
    ⟨by omega, by omega⟩
  · intro i hi; unfold labU HoareLoop2Coherent.labL; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro i hi; unfold labU HoareLoop2Coherent.labL
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show (dlogBase + 3 * k + (3 * i + 1) - dlogBase) / 3 = k + i by omega,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, testBit_div_pow]
  · intro i hi; unfold labU HoareLoop2Coherent.labL; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro j hj; unfold labU HoareLoop2Coherent.labL; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro q hq; exact labL_high dim D cl modulus dlogBase cb z _ h hz q hq

/-- the step's output label at the window of trip `k` is the loop's label after `k+1` trips -/
theorem labSOut_is_next (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labSOut cl cl modulus (dlogBase + 3 * k) (cbAt cl cb k)
        (bitWord (labU D cl modulus dlogBase cb k (z, x0)) dim)
        (valU D cl modulus x0 k / 2 ^ k % 2 ^ (cl + 2)) =
      labU D cl modulus dlogBase cb (k + 1) (z, x0) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hnext := cbAt_in_band D cl cb (k + 1) (by omega)
  have hsucc := cbAt_succ cl cb k
  have hcb : cb ≤ cbAt cl cb k := Nat.le_add_right _ _
  have hbit := valU_succ_testBit D cl modulus x0 k h.md_lt
  funext q
  unfold labSOut labS
  by_cases hq : q < dim
  · have hz' : (bitWord (labU D cl modulus dlogBase cb k (z, x0)) dim).testBit q =
        labU D cl modulus dlogBase cb k (z, x0) q := testBit_bitWord _ _ _ hq
    rw [hz']
    unfold labU HoareLoop2Coherent.labL
    rcases (show q < dlogBase ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * k ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase ≤ q ∧ q < dlogBase + 3 * k ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * k ≤ q ∧ q < dlogBase + 3 * k + 3 * (cl + 2) ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase + 3 * k ≤ q ∧ q < dlogBase + 3 * k + 3 * (cl + 2) ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * k + 3 * (cl + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧
          (q - dlogBase) % 3 = 1) ∨
        (dlogBase + 3 * k + 3 * (cl + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧
          (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (D + 2) ≤ q ∧ q < cbAt cl cb k) ∨
        (cbAt cl cb k ≤ q ∧ q < cbAt cl cb k + (2 * cl - 1)) ∨
        (cbAt cl cb k + (2 * cl - 1) ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
        (cb + (D - cl) * (D + cl - 2) ≤ q) by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [hbit, ite_eq_left (by omega)]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left]
      rw [hbit, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [hbit, ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), testBit_bitWord_high _ _ _ (by omega)]
    exact (labL_high dim D cl modulus dlogBase cb z _ h hz q (by omega)).symm

/-! ## §4 The step's context at the window -/

/-- the context of trip `k`'s step: `n = cl`, the window's base and trip `k`'s record base -/
def stepCtx (c : Ctx) (cl dlogBase cb k : Nat) : Ctx :=
  ((c.withVar "n" ((cl : Nat) : ℂ)).withVar "dlogBase" ((dlogBase + 3 * k : Nat) : ℂ)).withVar "cb"
    ((cbAt cl cb k : Nat) : ℂ)

theorem stepCtx_values (c : Ctx) (dim D cl modulus dlogBase cb k : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    HoareUnloop2StepCoherent.Values (stepCtx c cl dlogBase cb k) dim cl cl modulus
      (dlogBase + 3 * k) (cbAt cl cb k) :=
  ⟨by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hdim,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar],
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hcl,
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hmd,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar],
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar]⟩

#verify_clean source_fields
#verify_clean row_fields
#verify_clean valU_succ_testBit
#verify_clean step_layout
#verify_clean labU_is_step
#verify_clean labSOut_is_next

end FormalRV.Audit.AliceBob.Semantic.Unreduce
