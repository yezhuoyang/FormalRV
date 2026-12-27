import FormalRV.Compile.Lowering.Records.RecordLedger

/-!
# Iteration-major versus site-grouped loop record order

This module compares the order in which a loop executes, iterations before body sites (`executed`), with the
site-first grouping of exported summaries (`grouped`). `transpose` and `lookup` prove the two orders are
interchangeable for record lookup when distinct iterations cannot write the same source key (`SeparatedRows`);
body sites may overwrite one another within an iteration, and optional and nested writes are arbitrary finite
cell histories in newest-first order. `affine_same`, `disjoint_intervals`, `short_loop` and `short_lookup`
discharge the separation condition in common cases.
-/

namespace FormalRV.Compile.LoopRecordSummary

open FormalRV.QParamPPM
open RecordLedger (Write latest sameKey)

def executed (indices sites : List Nat) (cell : Nat → Nat → List Write) : List Write :=
  indices.flatMap (fun i ↦ sites.flatMap (cell i))

def grouped (indices sites : List Nat) (cell : Nat → Nat → List Write) : List Write :=
  sites.flatMap (fun s ↦ indices.flatMap (fun i ↦ cell i s))

def SeparatedRows (indices sites : List Nat) (cell : Nat → Nat → List Write) : Prop :=
  ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → ∀ s ∈ sites, ∀ t ∈ sites,
    ∀ a ∈ cell i s, ∀ b ∈ cell j t, ¬ (a.reg = b.reg ∧ a.index = b.index)

theorem latest_flatMap_congr (reg : CReg) (index : Nat) (xs : List Nat)
    (left right : Nat → List Write)
    (equal : ∀ x ∈ xs, latest reg index (left x) = latest reg index (right x)) :
    latest reg index (xs.flatMap left) = latest reg index (xs.flatMap right) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, RecordLedger.latest_append]
      rw [equal x (by simp), ih (fun y hy ↦ equal y (by simp [hy]))]

theorem latest_flatMap_select (reg : CReg) (index chosen : Nat) (indices : List Nat)
    (rows : Nat → List Write)
    (absent : ∀ i ∈ indices, i ≠ chosen → latest reg index (rows i) = none) :
    latest reg index (indices.flatMap rows) =
      if chosen ∈ indices then latest reg index (rows chosen) else none := by
  induction indices with
  | nil => simp [latest]
  | cons i rest ih =>
      simp only [List.flatMap_cons, RecordLedger.latest_append]
      rw [ih (fun j hj ↦ absent j (by simp [hj]))]
      by_cases same : i = chosen
      · subst i
        simp only [List.mem_cons_self, ite_true]
        split <;> cases latest reg index (rows chosen) <;> rfl
      · rw [absent i (by simp) same]
        simp [same, Ne.symm same]

/-- If a read belongs to one iteration, grouping by body site preserves the latest writer
inside that iteration, even when multiple body sites write that same source record. -/
theorem transpose_at (reg : CReg) (index chosen : Nat) (indices sites : List Nat)
    (cell : Nat → Nat → List Write) (present : chosen ∈ indices)
    (absent : ∀ i ∈ indices, i ≠ chosen → ∀ s ∈ sites,
      ∀ w ∈ cell i s, ¬ sameKey reg index w) :
    latest reg index (executed indices sites cell) =
      latest reg index (grouped indices sites cell) := by
  have row_absent (i : Nat) (hi : i ∈ indices) (different : i ≠ chosen) :
      latest reg index (sites.flatMap (cell i)) = none := by
    apply RecordLedger.absent
    intro w hw
    obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
    exact absent i hi different s hs w hw
  have actual := latest_flatMap_select reg index chosen indices
    (fun i ↦ sites.flatMap (cell i)) row_absent
  simp only [present, ite_true] at actual
  change latest reg index (indices.flatMap _) = latest reg index (sites.flatMap _)
  rw [actual]
  apply latest_flatMap_congr
  intro s hs
  have column := latest_flatMap_select reg index chosen indices (fun i ↦ cell i s)
    (fun i hi different ↦ RecordLedger.absent _ _ _ (absent i hi different s hs))
  simpa only [present, ite_true] using! column.symm

theorem transpose (indices sites : List Nat) (cell : Nat → Nat → List Write)
    (separated : SeparatedRows indices sites cell) (reg : CReg) (index : Nat) :
    latest reg index (executed indices sites cell) =
      latest reg index (grouped indices sites cell) := by
  classical
  by_cases hit : ∃ i ∈ indices, ∃ s ∈ sites, ∃ w ∈ cell i s, sameKey reg index w
  · obtain ⟨chosen, hc, site, hs, write, hw, key⟩ := hit
    apply transpose_at reg index chosen indices sites cell hc
    intro i hi different s hsite w hwrite hkey
    exact separated chosen hc i hi (Ne.symm different) site hs s hsite write hw w hwrite
      ⟨key.1.trans hkey.1.symm, key.2.trans hkey.2.symm⟩
  · have absent : ∀ i ∈ indices, ∀ s ∈ sites, ∀ w ∈ cell i s, ¬ sameKey reg index w := by
      intro i hi s hs w hw key
      exact hit ⟨i, hi, s, hs, w, hw, key⟩
    have left : latest reg index (executed indices sites cell) = none := by
      apply RecordLedger.absent
      intro w hw
      obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
      exact absent i hi s hs w hw
    have right : latest reg index (grouped indices sites cell) = none := by
      apply RecordLedger.absent
      intro w hw
      obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
      exact absent i hi s hs w hw
    exact left.trans right.symm

theorem lookup (indices sites : List Nat) (cell : Nat → Nat → List Write)
    (separated : SeparatedRows indices sites cell) (initial : ExecutionSimulation.Records)
    (reg : CReg) (index : Nat) :
    (RecordLedger.apply (executed indices sites cell) initial).lookup reg index =
      (RecordLedger.apply (grouped indices sites cell) initial).lookup reg index := by
  simp only [RecordLedger.lookup, transpose indices sites cell separated]

/-- Identical affine destination expressions at different body sites may overlap within
one trip. Positive stride makes those same destinations disjoint across distinct trips. -/
theorem affine_same (indices sites : List Nat) (cell : Nat → Nat → List Write)
    (base stride : Nat) (positive : 0 < stride)
    (shape : ∀ i ∈ indices, ∀ s ∈ sites, ∀ w ∈ cell i s, w.index = base + stride * i) :
    SeparatedRows indices sites cell := by
  intro i hi j hj different s hs t ht a ha b hb same
  have equal : stride * i = stride * j := by
    have h := same.2
    rw [shape i hi s hs a ha, shape j hj t ht b hb] at h
    exact Nat.add_left_cancel h
  exact different (Nat.eq_of_mul_eq_mul_left positive equal)

/-- Independent interval bounds justify skipping an entire conflicting summary; pointwise
inequality between two expressions using the same binder is insufficient. -/
theorem disjoint_intervals (a b : Write) (alo ahi blo bhi : Nat)
    (ha : alo ≤ a.index ∧ a.index ≤ ahi) (hb : blo ≤ b.index ∧ b.index ≤ bhi)
    (separate : ahi < blo ∨ bhi < alo) : ¬ (a.reg = b.reg ∧ a.index = b.index) := by
  intro same
  omega

theorem short_loop (count : Nat) (sites : List Nat) (cell : Nat → Nat → List Write)
    (short : count ≤ 1) : SeparatedRows (List.range count).reverse sites cell := by
  intro i hi j hj different
  have hi := List.mem_range.mp (List.mem_reverse.mp hi)
  have hj := List.mem_range.mp (List.mem_reverse.mp hj)
  exact False.elim (different (by omega))

theorem short_lookup (count : Nat) (sites : List Nat) (cell : Nat → Nat → List Write)
    (short : count ≤ 1) (initial : ExecutionSimulation.Records) (reg : CReg) (index : Nat) :
    (RecordLedger.apply (executed (List.range count).reverse sites cell) initial).lookup reg index =
      (RecordLedger.apply (grouped (List.range count).reverse sites cell) initial).lookup
        reg index :=
  lookup _ _ _ (short_loop count sites cell short) initial reg index

#verify_clean latest_flatMap_congr
#verify_clean latest_flatMap_select
#verify_clean transpose_at
#verify_clean transpose
#verify_clean lookup
#verify_clean affine_same
#verify_clean disjoint_intervals
#verify_clean short_loop
#verify_clean short_lookup

end FormalRV.Compile.LoopRecordSummary
