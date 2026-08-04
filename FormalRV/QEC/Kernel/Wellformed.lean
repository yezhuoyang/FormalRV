/-
  FormalRV.QEC.Kernel.Wellformed
  ──────────────────────────────
  **NO TWO LOGICAL PATCHES SHARE A PHYSICAL TILE — parametrically, at every register width.**

  This is the third of the owner's three obligations, and the one the other two lean on: ancilla
  freshness in a syndrome-extraction circuit is the same index-disjointness property, stated over
  qubit indices instead of tiles.

  ## ⚠ WHY THIS COULD NOT BE STATED UNTIL NOW

  `RegionE` was `List CellE`, so a patch footprint had a SYNTACTIC size and could not mention a
  parameter.  "Patch `i` of a register of width `W` occupies `W` tiles" was not writable, so
  "patches `i` and `j` are disjoint for `i ≠ j`" was not statable — not hard to prove, unstatable.
  `RegionE.rect` fixes that and this module collects the consequence.

  ## WHAT IS PROVED

      rowCells_disjoint            two spans of one row are disjoint when their columns do not meet
      rowCells_disjoint_of_row     …and any two spans of DIFFERENT rows are disjoint outright
      regFile_pairwiseDisjoint     ★★ a register file of `k` slots of width `w` is pairwise disjoint,
                                   at EVERY `k` and `w` — the board is well formed by construction
      bus_disjoint_from_regFile    ★★ the routing corridor collides with no slot
      regFile_slots_are_nonempty   ★ non-vacuity: at `w > 0` the slots really do occupy tiles

  The last matters: at `w = 0` every slot is `[]` and pairwise disjointness holds for the empty
  reason.  A disjointness theorem with no inhabitation witness is the shape this repository has
  shipped before, so the witness is written in the same increment.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §6.
-/
import FormalRV.QEC.Kernel.ResourceKernel
import FormalRV.QEC.Kernel.Syntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Wellformed

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. What a row span contains. -/

/-- **THE MEMBERSHIP LAW.**  `rowCells row col0 n` is exactly the tiles of row `row` whose column
lies in `[col0, col0 + n)`.  Everything below is this plus `omega`. -/
theorem mem_rowCells (row col0 n cr cc : Nat) :
    (cr, cc) ∈ rowCells row col0 n ↔ (cr = row ∧ col0 ≤ cc ∧ cc < col0 + n) := by
  induction n generalizing col0 with
  | zero => simp [rowCells]
  | succ n ih =>
      rw [rowCells, List.mem_cons, ih]
      simp only [Prod.mk.injEq]
      omega

/-! ## §2. ★ DISJOINTNESS OF SPANS. -/

/-- **★ TWO SPANS OF ONE ROW ARE DISJOINT WHEN THEIR COLUMNS DO NOT MEET.**  Either span may come
first, so a caller does not have to know which patch is to the left. -/
theorem rowCells_disjoint (row a m b n : Nat) (h : a + m ≤ b ∨ b + n ≤ a) :
    disjointR (rowCells row a m) (rowCells row b n) = true := by
  simp only [disjointR, List.all_eq_true, decide_eq_true_eq]
  rintro ⟨cr, cc⟩ hc
  rw [mem_rowCells] at hc
  rw [mem_rowCells]
  omega

/-- **★ AND SPANS OF DIFFERENT ROWS ARE DISJOINT OUTRIGHT** — the fact that lets a routing corridor
live in its own row and collide with nothing. -/
theorem rowCells_disjoint_of_row (r₁ r₂ a m b n : Nat) (h : r₁ ≠ r₂) :
    disjointR (rowCells r₁ a m) (rowCells r₂ b n) = true := by
  simp only [disjointR, List.all_eq_true, decide_eq_true_eq]
  rintro ⟨cr, cc⟩ hc
  rw [mem_rowCells] at hc
  rw [mem_rowCells]
  omega

/-! ## §3. ★★ THE REGISTER FILE. -/

/-- `k` logical patches of width `width`, laid side by side in row `row`: slot `j` occupies columns
`[j·width, (j+1)·width)`.  Listed from the top index down, matching the `alloc` stack. -/
def regFile (row width : Nat) : Nat → List Region
  | 0 => []
  | k + 1 => rowCells row (k * width) width :: regFile row width k

/-- A span starting at or beyond the whole file's right edge meets none of it. -/
theorem disjointAll_regFile (row width base : Nat) :
    ∀ k : Nat, k * width ≤ base → disjointAll (rowCells row base width) (regFile row width k) = true
  | 0, _ => rfl
  | k + 1, h => by
      have hk : k * width + width ≤ base := by
        have : (k + 1) * width = k * width + width := Nat.succ_mul k width
        omega
      simp only [regFile, disjointAll, List.all_cons, Bool.and_eq_true]
      refine ⟨rowCells_disjoint row base width (k * width) width (Or.inr hk), ?_⟩
      exact disjointAll_regFile row width base k (by omega)

/-- **★★ THE BOARD IS WELL FORMED.**  No two logical patches of the register file share a physical
tile — at EVERY slot count and EVERY width, with no loop entered and no numeral chosen.

This is "two logical surface blocks cannot share the same data qubits", parametrically. -/
theorem regFile_pairwiseDisjoint (row width : Nat) :
    ∀ k : Nat, pairwiseDisjoint (regFile row width k) = true
  | 0 => rfl
  | k + 1 => by
      simp only [regFile, pairwiseDisjoint, Bool.and_eq_true]
      exact ⟨disjointAll_regFile row width (k * width) k (Nat.le_refl _),
             regFile_pairwiseDisjoint row width k⟩

/-! ## §4. ★★ THE CORRIDOR CLEARS THE BOARD. -/

/-- **★★ A CORRIDOR IN ITS OWN ROW COLLIDES WITH NO SLOT**, at every width and every slot count.
This is `canAlloc`'s and `canRequest`'s `disjointAll` clause, discharged once for the whole file
rather than checked at a numeral. -/
theorem bus_disjoint_from_regFile (busRow row width : Nat) (h : busRow ≠ row) :
    ∀ (k a m : Nat), disjointAll (rowCells busRow a m) (regFile row width k) = true
  | 0, _, _ => rfl
  | k + 1, a, m => by
      simp only [regFile, disjointAll, List.all_cons, Bool.and_eq_true]
      exact ⟨rowCells_disjoint_of_row busRow row a m (k * width) width h,
             bus_disjoint_from_regFile busRow row width h k a m⟩

/-! ## §5. ★ NON-VACUITY — the slots are not all empty.

At `width = 0` every slot is `[]`, `pairwiseDisjoint` holds for the empty reason, and §3 would be a
theorem about nothing.  These pin that it is not. -/

/-- **★ AT POSITIVE WIDTH EVERY SLOT OCCUPIES TILES.** -/
theorem regFile_slots_are_nonempty (row width k : Nat) (hw : 0 < width) (hk : 0 < k) :
    (regFile row width k) ≠ [] ∧ (rowCells row (k * width) width).length = width := by
  refine ⟨?_, rowCells_length _ _ _⟩
  cases k with
  | zero => omega
  | succ k => simp [regFile]

/-- **★ AND THE FILE OCCUPIES `k · width` TILES** — so the board figure reads both parameters. -/
theorem regFile_area (row width : Nat) :
    ∀ k : Nat, cellsOf (regFile row width k) = k * width
  | 0 => by simp [regFile, cellsOf]
  | k + 1 => by
      simp only [regFile, cellsOf, rowCells_length]
      rw [show cellsOf (regFile row width k) = k * width from regFile_area row width k,
          Nat.succ_mul]
      omega

/-- **★★ THE ATTRIBUTABLE NEGATIVE CONTROL.**  A file whose stride is SMALLER than its slot width
overlaps, and `pairwiseDisjoint` says so.  Without this the §3 theorem could be passing because
`disjointR` is easy to satisfy rather than because the layout is sound. -/
theorem overlapping_slots_are_rejected :
    pairwiseDisjoint [rowCells 1 0 3, rowCells 1 2 3] = false := by decide

/-- ...and the same two spans ARE accepted once the stride clears the width, so the control
discriminates the LAYOUT and not the predicate. -/
theorem separated_slots_are_accepted :
    pairwiseDisjoint [rowCells 1 0 3, rowCells 1 3 3] = true := by decide

/-! ## §6. ★ THE SYNTAX SIDE — the floorplan a compiler can emit. -/

/-- Slot `i` of a register of width `w`, as SYNTAX: row `row`, columns `[i·w, i·w + w)`. -/
def slotE (row w : IdxExpr) (i : IdxExpr) : RegionE := .rect row (.mul i w) w

/-- **★★ THE SYNTAX EVALUATES TO THE SEMANTIC SLOT.**  So every theorem above transfers to the
compiled program, and the compiler can emit `alloc (slotE ..)` knowing the board stays well formed. -/
theorem evalRegion_slotE (env : String → Nat) (row w i : IdxExpr) :
    evalRegion env (slotE row w i)
      = rowCells (row.eval env) (i.eval env * w.eval env) (w.eval env) := rfl

/-- **★ AND A SLOT'S TILE COUNT IS THE REGISTER WIDTH**, at every width — the parametric footprint
that `RegionE = List CellE` could not express. -/
theorem slotE_size (env : String → Nat) (row w i : IdxExpr) :
    (evalRegion env (slotE row w i)).length = w.eval env := by
  rw [evalRegion_slotE, rowCells_length]

/-! ## §7. THE GATE. -/

#verify_clean mem_rowCells
#verify_clean rowCells_disjoint
#verify_clean rowCells_disjoint_of_row
#verify_clean disjointAll_regFile
#verify_clean regFile_pairwiseDisjoint
#verify_clean bus_disjoint_from_regFile
#verify_clean regFile_slots_are_nonempty
#verify_clean regFile_area
#verify_clean overlapping_slots_are_rejected
#verify_clean separated_slots_are_accepted
#verify_clean evalRegion_slotE
#verify_clean slotE_size

end FormalRV.QEC.Kernel.Wellformed
