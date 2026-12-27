import FormalRV.Audit.AliceBob.Semantic.Reduce.ReduceRow
import FormalRV.Audit.AliceBob.Semantic.Reduce.WindowArith
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2Coherent

/-!
# `abReduce` row: the row is `gLoop2`'s, and the labels of the trips on the window

The parsed row of `abReduce` has the binders, `requires`, `assumes`, `ensures` and `outcomes` of
Gidney2025's parsed `gLoop2` row `HoareLoop2Coherent.loopRow` (`row_is_gLoop2`, `source_fields`):
the two differ in the gadget's name and the resource clause only, so a block of one row is a block
of the other (`block_iff_loopRow`). The writers, the family, the layout `Layout`, the loop's label
`labL` and the label `labT` after `k` trips are therefore Gidney2025's, and this module states
nothing about them.

What it adds is the placement of the trips. The loop's function on the register is `gLoop2`'s
because the step at `n = D-1-k` is the step at `n = cl` on the window
(`WindowArith.step_at_window`); `valT_succ_testBit` reads that identity bit by bit. From it, the
label after `k` trips is the input label of Gidney2025's step at `n = cl` on the `cl + 2` cells
that start `D-1-k-cl` cells up, with the trip's `2*cl - 1` records at `cbAt cb cl k`
(`labT_is_step`), and the step's output label there is the label after `k + 1` trips
(`labSOut_is_next`); the cells below and above the window, and the part of the band the trip does
not write, are spectators of the step. `step_layout` gives the step's geometry at the window from
the loop's, and `stepCtx` the context in which the step's parsed row is read. `command` is the
lowered body, the chain of the trips.

It follows the part of Gidney2025's `HoareLoop2Coherent` that places `gLoop2`'s trips
(`step_layout`, `labT_is_step`, `labSOut_is_next`, `stepCtx` there, with the step at `n = D-1-k` on
the whole register). No callee body is read; the row is composed from the parsed row of
`gLoop2Step` in `ReduceSource`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.AliceBob.Semantic.Reduce

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop2StepCoherent (labS labSOut)
open FormalRV.Audit.Gidney2025.Loop2Arith (l2thrNat loop2StepNat)
open FormalRV.Audit.Gidney2025.ConstAdderMaps (testBit_split)
open FormalRV.Audit.Gidney2025.HoareLoop2Coherent (loopRow family input output Values Layout labL
  labT labL_high valT loop2StepNat_testBit_high loop2StepNat_testBit_mod labS_of_facts)
open WindowArith (step_at_window l2thr_self)

/-! ## §1 The row is `gLoop2`'s -/

/-- The parsed row of `abReduce` has the fields of the parsed row of `gLoop2` that a block reads. -/
theorem row_is_gLoop2 :
    reduceRow.binders = loopRow.binders ∧ reduceRow.requires = loopRow.requires ∧
    reduceRow.assumes = loopRow.assumes ∧ reduceRow.ensures = loopRow.ensures ∧
    reduceRow.outcomes = loopRow.outcomes ∧ reduceRow.given = loopRow.given :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- the row's `assumes` and `ensures` are Gidney2025's family on Gidney2025's writers -/
theorem source_fields :
    reduceRow.assumes = some { ket := family input } ∧
    reduceRow.ensures = some { ket := family output } := ⟨rfl, rfl⟩

/-- A command satisfies the `abReduce` row exactly when it satisfies the `gLoop2` row. -/
theorem block_iff_loopRow (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    Block reduceRow de fuel c dim C ↔ Block loopRow de fuel c dim C := Iff.rfl

/-! ## §2 The trips on the window -/

/-- The bits of the register value after trip `k`'s step: below the window the operand's own, from
the window up those of the step at `n = cl` on the window. -/
theorem valT_succ_testBit (D cl modulus x0 k : Nat) (hk : k < D - cl) (hmd : modulus < 2 ^ cl)
    (j : Nat) :
    (valT D cl modulus x0 (k + 1)).testBit j =
      if j < D - 1 - k - cl then (valT D cl modulus x0 k).testBit j
      else (loop2StepNat cl modulus (valT D cl modulus x0 k / 2 ^ (D - 1 - k - cl)) cl).testBit
        (j - (D - 1 - k - cl)) := by
  show (loop2StepNat cl modulus (valT D cl modulus x0 k) (D - 1 - k)).testBit j = _
  rw [step_at_window cl modulus _ (D - 1 - k) (by omega) hmd, Nat.add_comm,
    testBit_split (D - 1 - k - cl) _ _ j (Nat.mul_mod_right _ _)
      (Nat.mod_lt _ (Nat.two_pow_pos _))]
  by_cases hj : j < D - 1 - k - cl
  · rw [ite_eq_left hj, ite_eq_left hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · rw [ite_eq_right hj, ite_eq_right hj, Nat.testBit_two_pow_mul, decide_eq_true (by omega : j ≥ _),
      Bool.true_and]

/-- trip `k`'s geometry, from the loop's: the step at `n = cl` on its window, its records inside
the loop's band -/
theorem step_layout (dim D cl modulus dlogBase cb k : Nat) (h : Layout dim D cl modulus dlogBase cb)
    (hk : k < D - cl) :
    HoareLoop2StepCoherent.Layout dim cl cl modulus (dbAt dlogBase D cl k) (cbAt cb cl k) := by
  have hcl := h.cl2; have hclD := h.clD; have hmd := h.md_lt
  have hra := h.records_after; have hrf := h.records_fit
  have hge := cbAt_ge cb cl k
  have hnext := cbAt_le_band D cl cb (k + 1) (by omega)
  have hsucc := cbAt_succ cb cl k
  have hdb : dbAt dlogBase D cl k = dlogBase + 3 * (D - 1 - k - cl) := rfl
  exact ⟨hcl, le_rfl, hmd, by simpa using! hmd, by omega, by omega⟩

/-- the loop's label after `k` trips is trip `k`'s step input label on its window, at its own
spectator bits: the cells below and above the window are spectators of the step -/
theorem labT_is_step (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labT D cl modulus dlogBase cb k (z, x0) =
      labS (dbAt dlogBase D cl k) cl (cbAt cb cl k)
        (bitWord (labT D cl modulus dlogBase cb k (z, x0)) dim)
        (valT D cl modulus x0 k / 2 ^ (D - 1 - k - cl) % 2 ^ (cl + 2)) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hge := cbAt_ge cb cl k
  have hnext := cbAt_le_band D cl cb (k + 1) (by omega)
  have hsucc := cbAt_succ cb cl k
  have hdb : dbAt dlogBase D cl k = dlogBase + 3 * (D - 1 - k - cl) := rfl
  apply labS_of_facts dim (dbAt dlogBase D cl k) cl (cbAt cb cl k) _ _ ⟨by omega, by omega⟩
  · intro i hi; unfold labT labL; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro i hi; unfold labT labL
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show (dbAt dlogBase D cl k + (3 * i + 1) - dlogBase) / 3 = i + (D - 1 - k - cl) by omega,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow]
  · intro i hi; unfold labT labL; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro j hj; unfold labT labL; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro q hq; exact labL_high dim D cl modulus dlogBase cb z _ h hz q hq

/-- the step's output label at trip `k`'s window is the loop's label after `k+1` trips -/
theorem labSOut_is_next (dim D cl modulus dlogBase cb k z x0 : Nat)
    (h : Layout dim D cl modulus dlogBase cb) (hk : k < D - cl) (hz : z < 2 ^ dim) :
    labSOut cl cl modulus (dbAt dlogBase D cl k) (cbAt cb cl k)
        (bitWord (labT D cl modulus dlogBase cb k (z, x0)) dim)
        (valT D cl modulus x0 k / 2 ^ (D - 1 - k - cl) % 2 ^ (cl + 2)) =
      labT D cl modulus dlogBase cb (k + 1) (z, x0) := by
  have hcl := h.cl2; have hclD := h.clD; have hra := h.records_after; have hrf := h.records_fit
  have hge := cbAt_ge cb cl k
  have hnext := cbAt_le_band D cl cb (k + 1) (by omega)
  have hsucc := cbAt_succ cb cl k
  have hdb : dbAt dlogBase D cl k = dlogBase + 3 * (D - 1 - k - cl) := rfl
  have hthr : l2thrNat cl modulus cl < 2 ^ cl := by rw [l2thr_self]; exact h.md_lt
  have hbits := valT_succ_testBit D cl modulus x0 k hk h.md_lt
  funext q
  unfold labSOut labS
  by_cases hq : q < dim
  · have hz' : (bitWord (labT D cl modulus dlogBase cb k (z, x0)) dim).testBit q =
        labT D cl modulus dlogBase cb k (z, x0) q := testBit_bitWord _ _ _ hq
    rw [hz']
    unfold labT labL
    dsimp only
    rcases (show q < dlogBase ∨
        (dlogBase ≤ q ∧ q < dbAt dlogBase D cl k ∧ (q - dlogBase) % 3 = 1) ∨
        (dlogBase ≤ q ∧ q < dbAt dlogBase D cl k ∧ (q - dlogBase) % 3 ≠ 1) ∨
        (dbAt dlogBase D cl k ≤ q ∧ q < dbAt dlogBase D cl k + 3 * (cl + 2) ∧
          (q - dlogBase) % 3 = 1) ∨
        (dbAt dlogBase D cl k ≤ q ∧ q < dbAt dlogBase D cl k + 3 * (cl + 2) ∧
          (q - dlogBase) % 3 ≠ 1) ∨
        (dbAt dlogBase D cl k + 3 * (cl + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧
          (q - dlogBase) % 3 = 1) ∨
        (dbAt dlogBase D cl k + 3 * (cl + 2) ≤ q ∧ q < dlogBase + 3 * (D + 2) ∧
          (q - dlogBase) % 3 ≠ 1) ∨
        (dlogBase + 3 * (D + 2) ≤ q ∧ q < cbAt cb cl k) ∨
        (cbAt cb cl k ≤ q ∧ q < cbAt cb cl k + (2 * cl - 1)) ∨
        (cbAt cb cl k + (2 * cl - 1) ≤ q ∧ q < cb + (D - cl) * (D + cl - 2)) ∨
        (cb + (D - cl) * (D + cl - 2) ≤ q) by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [hbits, ite_eq_left (by omega)]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left]
      rw [hbits, ite_eq_right (by omega),
        show (q - dlogBase) / 3 - (D - 1 - k - cl) = (q - dbAt dlogBase D cl k) / 3 by omega]
      exact loop2StepNat_testBit_mod cl modulus _ cl hthr _ (by omega)
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [hbits, ite_eq_right (by omega), loop2StepNat_testBit_high cl modulus _ cl hthr _ (by omega),
        Nat.testBit_div_two_pow]
      congr 1; omega
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), testBit_bitWord_high _ _ _ (by omega)]
    exact (labL_high dim D cl modulus dlogBase cb z _ h hz q (by omega)).symm

/-! ## §3 The step's context at a trip, and the lowered body -/

/-- the loop's context for trip `k`'s step: the step's width `n = cl`, its register base and its
record base -/
def stepCtx (c : Ctx) (D cl dlogBase cb k : Nat) : Ctx :=
  ((c.withVar "n" ((cl : Nat) : ℂ)).withVar "dlogBase" ((dbAt dlogBase D cl k : Nat) : ℂ)).withVar
    "cb" ((cbAt cb cl k : Nat) : ℂ)

theorem stepCtx_values (c : Ctx) (dim D cl modulus dlogBase cb k : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    HoareLoop2StepCoherent.Values (stepCtx c D cl dlogBase cb k) dim cl cl modulus
      (dbAt dlogBase D cl k) (cbAt cb cl k) :=
  ⟨by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hdim,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar],
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hcl,
    by simpa [stepCtx, Ctx.withVar, Ctx.lookupVar] using! hv.hmd,
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar],
    by simp [stepCtx, Ctx.withVar, Ctx.lookupVar]⟩

/-- the lowered body: the chain of the trips (`abReduce_lower`), each Gidney2025's step command at
`n = cl` on the trip's window -/
noncomputable def command (dim D cl modulus dlogBase cb : Nat) : BaseCom dim :=
  comAsc (rdCell dim D cl modulus dlogBase cb) (D - cl)

#verify_clean row_is_gLoop2
#verify_clean source_fields
#verify_clean block_iff_loopRow
#verify_clean valT_succ_testBit
#verify_clean step_layout
#verify_clean labT_is_step
#verify_clean labSOut_is_next

end FormalRV.Audit.AliceBob.Semantic.Reduce
