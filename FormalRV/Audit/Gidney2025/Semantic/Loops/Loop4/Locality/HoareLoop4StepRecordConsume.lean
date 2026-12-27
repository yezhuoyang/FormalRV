import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4StepConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily

/-!
# Future record wires retained through the coherent fourth-step row

This module retains future record wires when consuming the coherent fourth-step row. `records` is the current
record band, and `row_on_records` shows that the row's discard set shrinks to it because the actual command
avoids future wires, which start and end at zero in the prepared family (`lab0_zero_above`,
`reset_superOf_zero`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepRecordConsume

open HoareDlogTables (Tables)

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ResourceProof (gDefs gL4StepReq)
open HoareLoop4Family (Index indices mem_indices)
open HoareLoop4StepCells (fuel Layout guard_of_requires)
open HoareLoop4StepCoherent (lab0 Outside onRail)
open HoareLoop4Admission (stepSize)
open HoareLoop1Contract (ampCtx ampCtx_values)
open HoareLoop4StepConsume (above row_on_family)
open HoareLoop4StepCells (inLab outLab)

def records (v : String → Nat) : List Nat :=
  (above (v "dim") (v "cb")).filter (fun q ↦ decide (q < v "cb" + stepSize v))

theorem records_mem (v : String → Nat) (h : Layout v) (q : Nat) :
    q ∈ records v ↔ v "cb" ≤ q ∧ q < v "cb" + stepSize v := by
  have hd := h.band_dim
  simp only [records, above, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem lab0_zero_above (v : String → Nat) (h : Layout v) (z a r q : Nat)
    (hz : z < 2 ^ v "cb") (hq : v "cb" + stepSize v ≤ q) :
    lab0 v (fun k ↦ z.testBit k) a r q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps v h
  have hcb : v "cb" ≤ q := (Nat.le_add_right _ _).trans hq
  rw [HoareLoop4StepCoherent.lab0_out v _ _ _ q (by unfold Outside onRail; omega)]
  exact Nat.testBit_eq_false_of_lt (hz.trans_le (Nat.pow_le_pow_right (by decide) hcb))

theorem reset_superOf_zero {ι : Type} (dim q : Nat) (hq : q < dim) (S : Finset ι)
    (α : ι → ℂ) (labels : ι → Nat → Bool) (hz : ∀ i ∈ S, labels i q = false) :
    c_eval (resetAt dim q) (superOf dim S α labels) = superOf dim S α labels := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  rw [c_eval_smul, HoareCascadeFamily.resetAt_outerOf dim q hq _ _
    (by rw [hz i hi, hz j hj])]
  have hu (k : ι) (hk : k ∈ S) : update (labels k) q false = labels k := by
    funext w
    by_cases he : w = q
    · subst w; simp [update, hz k hk]
    · simp [update, he, Ne.symm he]
  rw [hu i hi, hu j hj]

/-- The row's discard set shrinks to the current record band because the actual command
avoids future wires, and those wires start and end at zero in the prepared family. -/
theorem row_on_records (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c) (hi : v "i" < v "P")
    (hpre : ∀ α : Nat → ℂ, SProp'.holds gDefs (fuel F v) (ampCtx c v α) gL4StepReq.requires)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v) (C : BaseCom (v "dim"))
    (hB : Block gL4StepReq gDefs (fuel F v) c (v "dim") C)
    (hlocal : ∀ q, v "cb" + stepSize v ≤ q → ComAvoids q C) :
    forgetRest (v "dim") (records v)
        (c_eval C (superOf (v "dim") S α (fun i ↦ inLab v (canon i)))) =
      forgetRest (v "dim") (records v)
        (superOf (v "dim") S α (fun i ↦ outLab T v (canon i))) := by
  have h := HoareLoop4StepCells.layout v
    (guard_of_requires F _ v (ampCtx_values c v hv 0) (hpre 0))
  apply marginal_pair_retain_spectators C (above (v "dim") (v "cb"))
    (fun q ↦ decide (q < v "cb" + stepSize v))
  · intro q hq hk
    apply hlocal q
    simpa only [decide_eq_false_iff_not, not_lt] using! hk
  · intro q hq hk
    have hd := List.mem_range.mp (List.mem_filter.mp hq).1
    have hge : v "cb" + stepSize v ≤ q := by
      simpa only [decide_eq_false_iff_not, not_lt] using! hk
    apply reset_superOf_zero _ q hd
    intro i hi
    exact lab0_zero_above v h _ _ _ q ((mem_indices v _).mp (hcan i hi)).1 hge
  · intro q hq hk
    have hd := List.mem_range.mp (List.mem_filter.mp hq).1
    have hge : v "cb" + stepSize v ≤ q := by
      simpa only [decide_eq_false_iff_not, not_lt] using! hk
    apply reset_superOf_zero _ q hd
    intro i hi
    exact lab0_zero_above v h _ _ _ q ((mem_indices v _).mp (hcan i hi)).1 hge
  · exact row_on_family F c v hv T hT hi hpre S α canon hcan C hB

#verify_clean records_mem
#verify_clean lab0_zero_above
#verify_clean reset_superOf_zero
#verify_clean row_on_records

end FormalRV.Audit.Gidney2025.HoareLoop4StepRecordConsume
