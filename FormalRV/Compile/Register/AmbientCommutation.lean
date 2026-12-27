import FormalRV.Compile.Register.VirtualLayout
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Signed commutation test under virtual placement

Virtual placement preserves the full signed Pauli commutation test. The proof counts anticommuting tensor
positions (`anti`, `commutes_sum`); unused ambient wires contribute zero (`outside`). Operators on the same
block keep their commutation (`same_block`), and distinct inventory blocks have disjoint physical images,
without any geometric assumption (`different_blocks`).
-/

namespace FormalRV.Compile.AmbientCommutation

open FormalRV.Framework.PauliSem
open SignedPauliMatrix AddressedPauliMatrix
open scoped BigOperators

private theorem ops_map (p : PauliString) (hn : p.ops.length = n) :
    p.ops = (List.range n).map (pauliAt p) := by
  apply List.ext_getElem
  · simp [hn]
  · intro i hi hj
    simp [pauliAt, hi]

private theorem count_range (n : Nat) (f : Nat → Bool) :
    (List.range n).countP f = ∑ i ∈ Finset.range n, if f i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.countP_append, ih]
      simp

def anti (p q : PauliString) (i : Nat) : Nat :=
  if (pauliAt p i).commutes (pauliAt q i) then 0 else 1

theorem commutes_sum (p q : PauliString) (hp : p.ops.length = n) (hq : q.ops.length = n) :
    p.commutes q = ((∑ i ∈ Finset.range n, anti p q i) % 2 == 0) := by
  change ((p.ops.zip q.ops).countP (fun ab ↦ !ab.1.commutes ab.2) % 2 == 0) = _
  rw [ops_map p hp, ops_map q hq, List.zip_map', List.countP_map, count_range]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  cases h : (pauliAt p i).commutes (pauliAt q i) <;> simp [anti, h]

theorem outside (p : PauliString) (j : Nat) (hj : j < width)
    (absent : ∀ i < n, placement i ≠ j) :
    pauliAt (ambient width n placement p) j = .I := by
  have hf : (List.range n).find? (fun i ↦ placement i == j) = none := by
    apply List.find?_eq_none.mpr
    intro i hi
    simpa using! absent i (List.mem_range.mp hi)
  simp [pauliAt, ambient, hj, hf]

theorem same_block (p q : PauliString) (hp : p.ops.length = n) (hq : q.ops.length = n)
    (bounded : ∀ i < n, placement i < width)
    (injective : ∀ i < n, ∀ j < n, placement i = placement j → i = j) :
    (ambient width n placement p).commutes (ambient width n placement q) = p.commutes q := by
  rw [commutes_sum _ _ (ambient_width ..) (ambient_width ..), commutes_sum p q hp hq]
  congr 2
  let ap := ambient width n placement p
  let aq := ambient width n placement q
  calc
    ∑ j ∈ Finset.range width, anti ap aq j =
        ∑ j ∈ (Finset.range n).image placement, anti ap aq j := by
      symm
      apply Finset.sum_subset
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (bounded i (Finset.mem_range.mp hi))
      · intro j hj absent
        have out : ∀ i < n, placement i ≠ j := by
          intro i hi equal
          exact absent (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, equal⟩)
        have pp := outside p j (Finset.mem_range.mp hj) out
        have qq := outside q j (Finset.mem_range.mp hj) out
        simp [anti, ap, aq, pp, qq, Pauli.commutes]
    _ = ∑ i ∈ Finset.range n, anti ap aq (placement i) := by
      apply Finset.sum_image
      intro i hi j hj equal
      exact injective i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) equal
    _ = ∑ i ∈ Finset.range n, anti p q i := by
      apply Finset.sum_congr rfl
      intro i hi
      have ib := Finset.mem_range.mp hi
      have atP := ambient_at width n placement p i ib (bounded i ib)
        (fun j hj equal ↦ injective j hj i ib equal)
      have atQ := ambient_at width n placement q i ib (bounded i ib)
        (fun j hj equal ↦ injective j hj i ib equal)
      simp [anti, ap, aq, atP, atQ]

theorem different_blocks (p q : PauliString)
    (separate : ∀ i < n, ∀ j < m, left i ≠ right j) :
    (ambient width n left p).commutes (ambient width m right q) = true := by
  rw [commutes_sum _ _ (ambient_width ..) (ambient_width ..)]
  have zero : ∑ i ∈ Finset.range width,
      anti (ambient width n left p) (ambient width m right q) i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have ib := Finset.mem_range.mp hi
    by_cases present : ∃ j < n, left j = i
    · obtain ⟨j, hj, rfl⟩ := present
      have out := outside q (left j) ib (fun k hk ↦ (separate j hj k hk).symm)
      unfold anti
      rw [out]
      cases pauliAt (ambient width n left p) (left j) <;> rfl
    · have out := outside p i ib (by simpa using! present)
      simp [anti, out, Pauli.commutes]
  rw [zero]
  rfl

#verify_clean commutes_sum
#verify_clean outside
#verify_clean same_block
#verify_clean different_blocks

end FormalRV.Compile.AmbientCommutation
