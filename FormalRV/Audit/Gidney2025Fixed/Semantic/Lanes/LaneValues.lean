import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneLabels

/-!
# The dlog words a trip's first loop leaves

A lane's first loop at a trip adds, window by window, the lookup words of the tables at its table
offset (`dl`). When every window's ANF fold is a one-prime table delta `delta T' P' … i'`, the
word after `W1` windows is the input word plus their window sum (`dl_tables`), which the source's
telescoping (`iteration_telescopes`) evaluates. Three kinds of tables occur in the lane program:
- the serial tables of prime `i` (trips `t ≥ 1`): from the previous prime's word, the next
  prime's (`dl_serial`);
- the first trip's tables of prime `i`, the row `i` itself (a row-shifted table at index `0`):
  from a fresh register, the next prime's word (`dl_first`);
- the tail tables after prime `i - 1`, minus that row (the serial delta at `P' = i' = i`): from
  that prime's word, a clean register (`dl_tail`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open HoareDlogTables (Tables)
open HoareDlogValues (dAtN dPrevN)
open HoareDlogTelescoping (weightedWindows iteration_telescopes)
open HoareLoop1Value (windowSum)
open AnfFold (anfFoldN)
open scoped BigOperators

/-- when every window's ANF fold is a one-prime table delta, the dlog word after `n` windows is
the input word plus the window sum -/
theorem dl_tables (v : String → Nat) (tanf : Nat → Nat) (G : Geo v) (T : Tables) (P i : Nat)
    (htab : ∀ j < v "W1", ∀ a < 2 ^ v "w1",
      anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") a (2 ^ v "w1") =
        HoareLoop1Lookup.delta T P (v "W1") (v "D") (v "w1") i j a % 2 ^ v "D")
    (y x0 : Nat) (hy : y < 2 ^ v "m") (hx : x0 < 2 ^ v "D") :
    ∀ n, n ≤ v "W1" →
      dl v tanf n x0 y = (x0 + windowSum T n P (v "W1") (v "D") (v "w1") i y) % 2 ^ v "D"
  | 0, _ => by simp [dl, windowSum, Nat.mod_eq_of_lt hx]
  | n + 1, hn => by
    show (dl v tanf n x0 y + tv v tanf n y) % 2 ^ v "D" = _
    rw [dl_tables v tanf G T P i htab y x0 hy hx n (by omega)]
    unfold tv
    rw [HoareLoop1Contract.slice_eq_window v G n y (by omega) hy,
      htab n (by omega) (HoareLoop1CopyCells.window v n y)
        (by unfold HoareLoop1CopyCells.window; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
    unfold windowSum
    rw [Finset.sum_range_succ, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rfl

/-- the serial tables of prime `i`: from the previous prime's word, the next prime's -/
theorem dl_serial (v : String → Nat) (tanf : Nat → Nat) (G : Geo v) (T : Tables) (P i : Nat)
    (htab : ∀ j < v "W1", ∀ a < 2 ^ v "w1",
      anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") a (2 ^ v "w1") =
        HoareLoop1Lookup.delta T P (v "W1") (v "D") (v "w1") i j a % 2 ^ v "D")
    (y : Nat) (hy : y < 2 ^ v "m") :
    dl v tanf (v "W1") (weightedWindows (v "W1") (v "w1") y (dPrevN T P (v "W1") (v "w1") i) %
        2 ^ v "D") y =
      weightedWindows (v "W1") (v "w1") y (dAtN T P (v "W1") (v "w1") i) % 2 ^ v "D" := by
  rw [dl_tables v tanf G T P i htab y _ hy (Nat.mod_lt _ (Nat.two_pow_pos _)) (v "W1") le_rfl]
  exact iteration_telescopes T (v "W1") P (v "W1") (v "D") (v "w1") i y

/-- the table `T` from row `i` on -/
def tablesFromRow (T : Tables) (W1 w i : Nat) : Tables :=
  ⟨T.pr, T.gr, fun n ↦ T.dw (n + i * W1 * 2 ^ w)⟩

/-- the first trip's tables of prime `i`, the row `i` itself: from a fresh register, the next
prime's word -/
theorem dl_first (v : String → Nat) (tanf : Nat → Nat) (G : Geo v) (T : Tables) (P i : Nat)
    (hi : i < P)
    (htab : ∀ j < v "W1", ∀ a < 2 ^ v "w1",
      anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") a (2 ^ v "w1") =
        dAtN T P (v "W1") (v "w1") i j a % 2 ^ v "D")
    (y : Nat) (hy : y < 2 ^ v "m") :
    dl v tanf (v "W1") 0 y =
      weightedWindows (v "W1") (v "w1") y (dAtN T P (v "W1") (v "w1") i) % 2 ^ v "D" := by
  let T' := tablesFromRow T (v "W1") (v "w1") i
  have hrow (j a : Nat) : dAtN T' (P - i) (v "W1") (v "w1") 0 j a =
      dAtN T P (v "W1") (v "w1") i j a := by
    unfold dAtN
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    show T.dw ((0 * v "W1" + j) * 2 ^ v "w1" + a + i * v "W1" * 2 ^ v "w1") = _
    congr 1
    ring
  have htab' : ∀ j < v "W1", ∀ a < 2 ^ v "w1",
      anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") a (2 ^ v "w1") =
        HoareLoop1Lookup.delta T' (P - i) (v "W1") (v "D") (v "w1") 0 j a % 2 ^ v "D" := by
    intro j hj a ha
    rw [htab j hj a ha]
    unfold HoareLoop1Lookup.delta
    simp only [dPrevN, ite_true, Nat.zero_mod, Nat.sub_zero, hrow]
    rw [Nat.add_mod_right]
  have e := dl_serial v tanf G T' (P - i) 0 htab' y hy
  have hz : weightedWindows (v "W1") (v "w1") y (dPrevN T' (P - i) (v "W1") (v "w1") 0) = 0 := by
    unfold weightedWindows; simp [dPrevN]
  rw [hz, Nat.zero_mod] at e
  rw [e]
  unfold weightedWindows
  simp only [hrow]

/-- the tail tables after prime `i - 1`, minus that row: from that prime's word, a clean
register -/
theorem dl_tail (v : String → Nat) (tanf : Nat → Nat) (G : Geo v) (T : Tables) (P i : Nat)
    (hi : 0 < i) (hiP : i ≤ P)
    (htab : ∀ j < v "W1", ∀ a < 2 ^ v "w1",
      anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") a (2 ^ v "w1") =
        HoareLoop1Lookup.delta T i (v "W1") (v "D") (v "w1") i j a % 2 ^ v "D")
    (y : Nat) (hy : y < 2 ^ v "m") :
    dl v tanf (v "W1") (weightedWindows (v "W1") (v "w1") y (dAtN T P (v "W1") (v "w1") (i - 1)) %
        2 ^ v "D") y = 0 := by
  have hp : dPrevN T i (v "W1") (v "w1") i = dAtN T P (v "W1") (v "w1") (i - 1) := by
    funext j a
    unfold dPrevN dAtN
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e := dl_serial v tanf G T i i htab y hy
  rw [hp] at e
  rw [e]
  unfold weightedWindows
  simp [dAtN]

#verify_clean dl_tables
#verify_clean dl_serial
#verify_clean dl_first
#verify_clean dl_tail

end FormalRV.Audit.Gidney2025Fixed.Lanes
