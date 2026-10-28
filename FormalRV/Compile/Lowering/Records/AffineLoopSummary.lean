import FormalRV.Compile.Lowering.Records.LoopRecordSummary

/-!
# Affine-summary admission for loop record order

This module defines a decidable affine-summary admission condition (`Entry`, `Compatible`, `check`) and
derives the loop record-order invariant from it (`index_bounds`, `compatible_sound`, `cell_key`, `separated`,
`lookup`). Source coefficients and bounds are evaluated naturals, while target bands and runtime outcomes may
vary independently at every site and iteration. Connecting evaluated coefficients to the production symbolic
normalizer is a distinct lowering obligation.
-/

namespace FormalRV.Compile.AffineLoopSummary

open FormalRV.QParamPPM
open RecordLedger (Write)

structure Entry where
  reg : CReg
  base : Nat
  stride : Nat

def Entry.index (entry : Entry) (i : Nat) := entry.base + entry.stride * i

def Compatible (count : Nat) (a b : Entry) : Prop :=
  a.reg ≠ b.reg ∨ (a.base = b.base ∧ a.stride = b.stride) ∨
    a.index (count - 1) < b.base ∨ b.index (count - 1) < a.base

instance (count : Nat) (a b : Entry) : Decidable (Compatible count a b) := by
  unfold Compatible
  infer_instance

def check (count : Nat) (sites : List Nat) (entries : Nat → Entry) : Bool :=
  sites.all fun s ↦ decide (0 < (entries s).stride) &&
    sites.all (fun t ↦ decide (Compatible count (entries s) (entries t)))

def cell (entries : Nat → Entry) (pairs : Nat → Nat → TargetExecution.Pair)
    (taken : Nat → Nat → Bool) (i site : Nat) : List Write :=
  if taken i site then [⟨(entries site).reg, (entries site).index i, pairs i site⟩] else []

theorem index_bounds (entry : Entry) (count i : Nat) (inside : i < count) :
    entry.base ≤ entry.index i ∧ entry.index i ≤ entry.index (count - 1) := by
  constructor
  · exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left entry.stride (by omega)) _

theorem compatible_sound (count i j : Nat) (a b : Entry)
    (hi : i < count) (hj : j < count) (different : i ≠ j)
    (positive : 0 < a.stride) (compatible : Compatible count a b) :
    ¬ (a.reg = b.reg ∧ a.index i = b.index j) := by
  intro same
  rcases compatible with registers | equal | left | right
  · exact registers same.1
  · have multiplied : a.stride * i = a.stride * j := by
      have h := same.2
      simp only [Entry.index, ← equal.1, ← equal.2] at h
      exact Nat.add_left_cancel h
    exact different (Nat.eq_of_mul_eq_mul_left positive multiplied)
  · have ha := index_bounds a count i hi
    have hb := index_bounds b count j hj
    omega
  · have ha := index_bounds a count i hi
    have hb := index_bounds b count j hj
    omega

theorem cell_key (entries : Nat → Entry) (pairs : Nat → Nat → TargetExecution.Pair)
    (taken : Nat → Nat → Bool) (i site : Nat) (w : Write)
    (member : w ∈ cell entries pairs taken i site) :
    w.reg = (entries site).reg ∧ w.index = (entries site).index i := by
  unfold cell at member
  split at member
  · obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, rfl⟩
  · simp at member

/-- Admission computes all pairwise conditions; separation is a conclusion, including
arbitrary guarded writes and zero iterations. -/
theorem separated (count : Nat) (sites : List Nat) (entries : Nat → Entry)
    (pairs : Nat → Nat → TargetExecution.Pair) (taken : Nat → Nat → Bool)
    (accepted : check count sites entries = true) :
    LoopRecordSummary.SeparatedRows (List.range count).reverse sites
      (cell entries pairs taken) := by
  intro i hi j hj different s hs t ht a ha b hb same
  have checks := Bool.and_eq_true_iff.mp (List.all_eq_true.mp accepted s hs)
  have positive : 0 < (entries s).stride := of_decide_eq_true checks.1
  have compatible : Compatible count (entries s) (entries t) :=
    of_decide_eq_true (List.all_eq_true.mp checks.2 t ht)
  have ak := cell_key entries pairs taken i s a ha
  have bk := cell_key entries pairs taken j t b hb
  exact compatible_sound count i j (entries s) (entries t)
    (List.mem_range.mp (List.mem_reverse.mp hi))
    (List.mem_range.mp (List.mem_reverse.mp hj)) different positive compatible
    ⟨ak.1.symm.trans (same.1.trans bk.1), ak.2.symm.trans (same.2.trans bk.2)⟩

theorem lookup (count : Nat) (sites : List Nat) (entries : Nat → Entry)
    (pairs : Nat → Nat → TargetExecution.Pair) (taken : Nat → Nat → Bool)
    (accepted : check count sites entries = true) (initial : ExecutionSimulation.Records)
    (reg : CReg) (index : Nat) :
    (RecordLedger.apply (LoopRecordSummary.executed (List.range count).reverse sites
      (cell entries pairs taken)) initial).lookup reg index =
    (RecordLedger.apply (LoopRecordSummary.grouped (List.range count).reverse sites
      (cell entries pairs taken)) initial).lookup reg index :=
  LoopRecordSummary.lookup _ _ _ (separated count sites entries pairs taken accepted)
    initial reg index

#verify_clean index_bounds
#verify_clean compatible_sound
#verify_clean cell_key
#verify_clean separated
#verify_clean lookup

end FormalRV.Compile.AffineLoopSummary
