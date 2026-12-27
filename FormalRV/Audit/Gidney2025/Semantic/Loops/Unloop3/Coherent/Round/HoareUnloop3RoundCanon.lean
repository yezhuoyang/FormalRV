import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundUse

/-!
# Round admission cells and canonical half members

This module gives the round's admission cells for its two halves (`cellsA`, `cellsB`, spelled out by `ZA` and
`ZB`), and the canonical reading of an admitted label as a half's member label. A label meeting HalfA's cells
is HalfA's member at its own spectator word, window and residue with accumulator `0` (`canonA`); a label
meeting HalfB's cells is HalfB's member at its own words (`canonB`). The halves' exit maps change a label only
on the accumulator rail and the half's record band.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open ReadoutGraphSupport (Meets)

/-! ### Words read off a label -/

/-- The window a label holds. -/
def xW (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun i ↦ f (dlogLo v + 3 * i)) (v "w3")

/-- The residue a label holds. -/
def rW (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun i ↦ f (v "resBase" + 1 + 3 * i)) (v "W3b" * v "w3")

/-- The accumulator a label holds. -/
def aW (v : String → Nat) (f : Nat → Bool) : Nat := HoareUnloop3StepCells.accW v f

/-! ### Cell lists -/

/-- Zero cells on a wire list. -/
def zc (ws : List Nat) : List (Nat × Bool) := ws.map (fun q ↦ (q, false))

theorem meets_zc (ws : List Nat) (f : Nat → Bool) :
    Meets (zc ws) f ↔ ∀ q ∈ ws, f q = false := by
  unfold Meets zc
  simp

theorem meets_wc (a n m : Nat) (f : Nat → Bool) :
    Meets (QParamSpec.Hoare.wordBandCells a n m) f ↔ ∀ t < n, f (a + t) = m.testBit t := by
  unfold Meets QParamSpec.Hoare.wordBandCells
  simp

theorem meets_append (L M : List (Nat × Bool)) (f : Nat → Bool) :
    Meets (L ++ M) f ↔ Meets L f ∧ Meets M f := by
  unfold Meets
  simp only [List.mem_append]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun h p hp ↦ hp.elim (h.1 p) (h.2 p)⟩

/-- HalfA's clear cells (its accumulator rail and record band included). -/
def cellsA (v : String → Nat) : List (Nat × Bool) :=
  zc [slotA v, flag v] ++ zc (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) ++
    zc (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) ++
    zc (strideWires (v "helpBase") 3 (v "ell" + 1)) ++
    zc (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) ++
    zc (strideWires (v "addrBase") 1 (2 * v "w3")) ++
    zc (strideWires (v "cb") 1 (v "W3b" * bandWidth v))

/-- HalfB's cells: its saved bits and its clear wires (not its accumulator rail). -/
def cellsB (v : String → Nat) : List (Nat × Bool) :=
  QParamSpec.Hoare.wordBandCells (slotB0 v) (v "W3b") (v "ms") ++ zc [flag v] ++
    zc (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) ++
    zc (strideWires (v "helpBase") 3 (v "ell" + 1)) ++
    zc (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) ++
    zc (strideWires (v "addrBase") 1 (2 * v "w3")) ++
    zc (strideWires (v "cb") 1 (v "W3b" * bandWidth v))

theorem zc_stride_iff (a s n : Nat) (f : Nat → Bool) :
    Meets (zc (strideWires a s n)) f ↔ ∀ i < n, f (a + s * i) = false := by
  rw [meets_zc]
  constructor
  · intro h i hi
    exact h _ ((mem_strideWires _ _ _ _).mpr ⟨i, hi, rfl⟩)
  · intro h q hq
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires _ _ _ _).mp hq
    exact h j hj

theorem zc_stride1_iff (a n : Nat) (f : Nat → Bool) :
    Meets (zc (strideWires a 1 n)) f ↔ ∀ t < n, f (a + t) = false := by
  rw [zc_stride_iff]
  simp

theorem zc_two_iff (a b : Nat) (f : Nat → Bool) :
    Meets (zc [a, b]) f ↔ f a = false ∧ f b = false := by
  rw [meets_zc]; simp

theorem zc_one_iff (a : Nat) (f : Nat → Bool) : Meets (zc [a]) f ↔ f a = false := by
  rw [meets_zc]; simp

/-- HalfA's clear cells, spelled out. -/
structure ZA (v : String → Nat) (f : Nat → Bool) : Prop where
  slot : f (slotA v) = false
  flg : f (flag v) = false
  r2 : ∀ i < v "ell" + 1, f (v "helpBase" + 2 + 3 * i) = false
  r1 : ∀ i < v "ell" + 1, f (v "helpBase" + 1 + 3 * i) = false
  r0 : ∀ i < v "ell" + 1, f (v "helpBase" + 3 * i) = false
  pp : ∀ t < 2 ^ (2 * v "w3"), f (v "ppBase" + t) = false
  addr : ∀ t < 2 * v "w3", f (v "addrBase" + t) = false
  band : ∀ t < v "W3b" * bandWidth v, f (v "cb" + t) = false

theorem meetsA_iff (v : String → Nat) (f : Nat → Bool) : Meets (cellsA v) f ↔ ZA v f := by
  simp only [cellsA, meets_append, zc_stride_iff, zc_two_iff, one_mul]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.slot, h.flg⟩, h.r2⟩, h.r1⟩, h.r0⟩, h.pp⟩, h.addr⟩, h.band⟩

/-- HalfB's cells, spelled out. -/
structure ZB (v : String → Nat) (f : Nat → Bool) : Prop where
  ms : ∀ t < v "W3b", f (slotB0 v + t) = (v "ms").testBit t
  flg : f (flag v) = false
  r2 : ∀ i < v "ell" + 1, f (v "helpBase" + 2 + 3 * i) = false
  r0 : ∀ i < v "ell" + 1, f (v "helpBase" + 3 * i) = false
  pp : ∀ t < 2 ^ (2 * v "w3"), f (v "ppBase" + t) = false
  addr : ∀ t < 2 * v "w3", f (v "addrBase" + t) = false
  band : ∀ t < v "W3b" * bandWidth v, f (v "cb" + t) = false

theorem meetsB_iff (v : String → Nat) (f : Nat → Bool) : Meets (cellsB v) f ↔ ZB v f := by
  simp only [cellsB, meets_append, zc_stride_iff, zc_one_iff, meets_wc, one_mul]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.ms, h.flg⟩, h.r2⟩, h.r0⟩, h.pp⟩, h.addr⟩, h.band⟩

/-! ### Canonical readings -/

theorem stride3_idx (b q n : Nat) (h1 : b ≤ q) (h2 : q < b + 3 * n) (h3 : (q - b) % 3 = 0) :
    (q - b) / 3 < n ∧ q = b + 3 * ((q - b) / 3) := by
  constructor <;> omega

theorem at_off (P : Nat → Bool) (a q : Nat) (h : a ≤ q) (hP : P (a + (q - a)) = false) :
    false = P q := by
  rw [show a + (q - a) = q by omega] at hP; exact hP.symm

/-- A label meeting HalfA's cells is HalfA's member at its own words, accumulator `0`. -/
theorem canonA (v : String → Nat) (f : Nat → Bool) (hf : Meets (cellsA v) f) (q : Nat)
    (hq : q < v "dim") :
    hLab v (bitWord f (v "dim")) (xW v f) (rW v f) 0 q = f q := by
  have z := (meetsA_iff v f).mp hf
  rw [hLab_ite]
  by_cases c1 : q = slotA v
  · rw [ite_eq_left c1, c1]; exact z.slot.symm
  rw [ite_eq_right c1]
  by_cases c2 : q = flag v
  · rw [ite_eq_left c2, c2]; exact z.flg.symm
  rw [ite_eq_right c2]
  by_cases c3 : v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 2)) % 3 = 0
  · rw [ite_eq_left c3]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c3.1 c3.2.1 c3.2.2
    rw [he]; exact (z.r2 _ hi).symm
  rw [ite_eq_right c3]
  by_cases c4 : v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0
  · rw [ite_eq_left c4, Nat.zero_testBit]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c4.1 c4.2.1 c4.2.2
    rw [he]; exact (z.r1 _ hi).symm
  rw [ite_eq_right c4]
  by_cases c5 : v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
      (q - v "helpBase") % 3 = 0
  · rw [ite_eq_left c5]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c5.1 c5.2.1 c5.2.2
    rw [he]; exact (z.r0 _ hi).symm
  rw [ite_eq_right c5]
  by_cases c6 : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3")
  · rw [ite_eq_left c6]; exact at_off f _ q c6.1 (z.pp _ (by omega))
  rw [ite_eq_right c6]
  by_cases c7 : v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3"
  · rw [ite_eq_left c7]; exact at_off f _ q c7.1 (z.addr _ (by omega))
  rw [ite_eq_right c7]
  by_cases c8 : v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * (v "W3b" * v "w3") ∧
      (q - (v "resBase" + 1)) % 3 = 0
  · rw [ite_eq_left c8]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c8.1 c8.2.1 c8.2.2
    unfold rW
    rw [testBit_bitWord _ _ _ hi, ← he]
  rw [ite_eq_right c8]
  by_cases c9 : dlogLo v ≤ q ∧ q < dlogLo v + 3 * v "w3" ∧ (q - dlogLo v) % 3 = 0
  · rw [ite_eq_left c9]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c9.1 c9.2.1 c9.2.2
    unfold xW
    rw [testBit_bitWord _ _ _ hi, ← he]
  rw [ite_eq_right c9]
  by_cases c10 : hEnd v ≤ q ∧ q < hEnd v + (v "dim" - hEnd v)
  · rw [ite_eq_left c10, Nat.testBit_shiftRight, show hEnd v + (q - hEnd v) = q by omega,
      testBit_bitWord _ _ _ hq]
  rw [ite_eq_right c10]
  by_cases c11 : 0 ≤ q ∧ q < 0 + v "cb"
  · rw [ite_eq_left c11, Nat.sub_zero, testBit_bitWord _ _ _ hq]
  rw [ite_eq_right c11]
  unfold hEnd at c10
  exact at_off f _ q (by omega) (z.band _ (by omega))

/-- A label meeting HalfB's cells is HalfB's member at its own words. -/
theorem canonB (v : String → Nat) (f : Nat → Bool) (hf : Meets (cellsB v) f) (q : Nat)
    (hq : q < v "dim") :
    hLabB v (v "ms") (bitWord f (v "dim")) (xW v f) (rW v f) (aW v f) q = f q := by
  have z := (meetsB_iff v f).mp hf
  rw [hLabB_ite]
  by_cases c1 : slotB0 v ≤ q ∧ q < slotB0 v + v "W3b"
  · rw [ite_eq_left c1, ← z.ms (q - slotB0 v) (by omega), show slotB0 v + (q - slotB0 v) = q by omega]
  rw [ite_eq_right c1]
  by_cases c2 : q = flag v
  · rw [ite_eq_left c2, c2]; exact z.flg.symm
  rw [ite_eq_right c2]
  by_cases c3 : v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 2)) % 3 = 0
  · rw [ite_eq_left c3]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c3.1 c3.2.1 c3.2.2
    rw [he]; exact (z.r2 _ hi).symm
  rw [ite_eq_right c3]
  by_cases c4 : v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0
  · rw [ite_eq_left c4]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c4.1 c4.2.1 c4.2.2
    unfold aW HoareUnloop3StepCells.accW
    rw [testBit_bitWord _ _ _ hi]
    congr 1; omega
  rw [ite_eq_right c4]
  by_cases c5 : v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
      (q - v "helpBase") % 3 = 0
  · rw [ite_eq_left c5]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c5.1 c5.2.1 c5.2.2
    rw [he]; exact (z.r0 _ hi).symm
  rw [ite_eq_right c5]
  by_cases c6 : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3")
  · rw [ite_eq_left c6]; exact at_off f _ q c6.1 (z.pp _ (by omega))
  rw [ite_eq_right c6]
  by_cases c7 : v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3"
  · rw [ite_eq_left c7]; exact at_off f _ q c7.1 (z.addr _ (by omega))
  rw [ite_eq_right c7]
  by_cases c8 : v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * (v "W3b" * v "w3") ∧
      (q - (v "resBase" + 1)) % 3 = 0
  · rw [ite_eq_left c8]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c8.1 c8.2.1 c8.2.2
    unfold rW
    rw [testBit_bitWord _ _ _ hi, ← he]
  rw [ite_eq_right c8]
  by_cases c9 : dlogLo v ≤ q ∧ q < dlogLo v + 3 * v "w3" ∧ (q - dlogLo v) % 3 = 0
  · rw [ite_eq_left c9]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c9.1 c9.2.1 c9.2.2
    unfold xW
    rw [testBit_bitWord _ _ _ hi, ← he]
  rw [ite_eq_right c9]
  by_cases c10 : hEnd v ≤ q ∧ q < hEnd v + (v "dim" - hEnd v)
  · rw [ite_eq_left c10, Nat.testBit_shiftRight, show hEnd v + (q - hEnd v) = q by omega,
      testBit_bitWord _ _ _ hq]
  rw [ite_eq_right c10]
  by_cases c11 : 0 ≤ q ∧ q < 0 + v "cb"
  · rw [ite_eq_left c11, Nat.sub_zero, testBit_bitWord _ _ _ hq]
  rw [ite_eq_right c11]
  unfold hEnd at c10
  exact at_off f _ q (by omega) (z.band _ (by omega))

#verify_clean canonA
#verify_clean canonB

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
