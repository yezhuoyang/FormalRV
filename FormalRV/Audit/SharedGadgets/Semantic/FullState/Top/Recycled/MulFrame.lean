import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Recycled.Window
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulRwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Measure

/-!
# The multiplication of window `m`, framed for the window loop

GE2021's multiplication row (`rm_rowAction`) acts on the words it admits, with its records
`[cb, cb + nR)` forgotten.  For the window loop the admitted words are the cell list `mulCells`
(the carries, the lookup-output area, the zones and the record band clear, the control set), and
the word map leaves the earlier windows' records alone:

* `mulCells_pre`: an admitted word is a fixed point of the row's input map;
* `mulOut_off`: the output agrees with the input on every wire outside the registers, the
  scratch and the record band; `mulOut_clrN`: it commutes with clearing such wires;
  `mulOut_band`: it clears the record band.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.Driver

open FormalRV.Audit.Shared.WordContract (setRegN getRegN testBit_setRegN Cells clrN testBit_clrN)
open FormalRV.Audit.Shared.Runway (rmPN rmWN)
open FormalRV.Audit.SharedGadgets.Runway (rmQN mrClrN mrPreN)
open FormalRV.Audit.SharedGadgets.FullState (cells_zeroBand cells_append)
open FormalRV.QParamSpec.Hoare (zeroBandCells)

section Frame

variable (T : Nat → Nat) (P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR : Nat)

/-- The words the multiplication admits. -/
def mulCells : List (Nat × Bool) :=
  zeroBandCells (pb + P * L) P ++ zeroBandCells (wb + P * L) P ++ zeroBandCells ob (P * (L + 1)) ++
    zeroBandCells az nZ ++ zeroBandCells cb nR ++ [(ctrl, true)]

/-- The multiplication's word map: GE2021's `rmQN` at the window wires, its record band cleared. -/
def mulOut (z : Nat) : Nat :=
  setRegN (rmQN T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM z) cb nR 0

/-- The wires the multiplication writes: the two registers (with their carries), the lookup-output
area, the zones, the control and its record band. -/
def MulWrites (w : Nat) : Prop :=
  (pb ≤ w ∧ w < pb + P * (L + 1)) ∨ (wb ≤ w ∧ w < wb + P * (L + 1)) ∨
    (ob ≤ w ∧ w < ob + P * (L + 1)) ∨ (az ≤ w ∧ w < az + nZ) ∨ w = ctrl ∨ (cb ≤ w ∧ w < cb + nR)

variable {T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR}

theorem mulCells_iff (x : Nat) :
    Cells (mulCells P L pb wb ob az nZ ctrl cb nR) x ↔
      (∀ i < P, x.testBit (pb + P * L + i) = false) ∧
      (∀ i < P, x.testBit (wb + P * L + i) = false) ∧
      (∀ i < P * (L + 1), x.testBit (ob + i) = false) ∧
      (∀ i < nZ, x.testBit (az + i) = false) ∧ (∀ i < nR, x.testBit (cb + i) = false) ∧
      x.testBit ctrl = true := by
  simp only [mulCells, cells_append, cells_zeroBand]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, by simpa using h6 (ctrl, true) (by simp)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, fun p hp ↦ ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact h6

/-- An admitted word is a fixed point of the multiplication's input map. -/
theorem mulCells_pre (x : Nat) (hx : Cells (mulCells P L pb wb ob az nZ ctrl cb nR) x) :
    mrPreN P L pb wb ob az nZ ctrl cb nR x = x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mulCells_iff x).mp hx
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [mrPreN, mrClrN, testBit_setRegN, Nat.zero_testBit]
  split_ifs with c1 c2 c3 c4 c5 c6
  · have := h5 (q - cb) (by omega); rw [show cb + (q - cb) = q by omega] at this; simp [this]
  · have : q = ctrl := by omega
    subst this; simp [h6]
  · have := h4 (q - az) (by omega); rw [show az + (q - az) = q by omega] at this; simp [this]
  · have := h3 (q - ob) (by omega); rw [show ob + (q - ob) = q by omega] at this; simp [this]
  · have := h2 (q - (wb + P * L)) (by omega)
    rw [show wb + P * L + (q - (wb + P * L)) = q by omega] at this; simp [this]
  · have := h1 (q - (pb + P * L)) (by omega)
    rw [show pb + P * L + (q - (pb + P * L)) = q by omega] at this; simp [this]
  · rfl

/-- **The output agrees with the input off the wires it writes.** -/
theorem mulOut_off (z w : Nat) (hw : ¬ MulWrites P L pb wb ob az nZ ctrl cb nR w) :
    (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR z).testBit w = z.testBit w := by
  unfold MulWrites at hw
  unfold mulOut rmQN
  simp only [mrClrN, testBit_setRegN]
  have hPL : P * (L + 1) = P * L + P := by ring
  split_ifs <;> first | rfl | omega

/-- The output clears its record band. -/
theorem mulOut_band (z w : Nat) (h1 : cb ≤ w) (h2 : w < cb + nR) :
    (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR z).testBit w = false := by
  unfold mulOut
  rw [testBit_setRegN, ite_eq_left ⟨h1, h2⟩, Nat.zero_testBit]

/-- **The output commutes with clearing wires it neither reads nor writes.** -/
theorem mulOut_clrN (B : List Nat) (z : Nat)
    (hB : ∀ w ∈ B, ¬ MulWrites P L pb wb ob az nZ ctrl cb nR w ∧ (w < xw ∨ xw + wE ≤ w)) :
    mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR (clrN B z) =
      clrN B (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR z) := by
  have hPL : P * (L + 1) = P * L + P := by ring
  have hr : ∀ E M, (∀ w ∈ B, w < E ∨ E + M ≤ w) → getRegN (clrN B z) E M = getRegN z E M :=
    fun E M h ↦ FormalRV.Audit.Shared.WordContract.getRegN_clrN_off B z E M h
  have hpb : ∀ w ∈ B, w < pb ∨ pb + P * L ≤ w := by
    intro w hw; have := (hB w hw).1; unfold MulWrites at this; omega
  have hwb : ∀ w ∈ B, w < wb ∨ wb + P * L ≤ w := by
    intro w hw; have := (hB w hw).1; unfold MulWrites at this; omega
  have hxw : ∀ w ∈ B, w < xw ∨ xw + wE ≤ w := fun w hw ↦ (hB w hw).2
  apply Nat.eq_of_testBit_eq
  intro q
  unfold mulOut rmQN
  rw [hr pb (P * L) hpb, hr wb (P * L) hwb, hr xw wE hxw]
  simp only [mrClrN, testBit_setRegN, testBit_clrN]
  by_cases hq : q ∈ B
  · have h := (hB q hq).1
    unfold MulWrites at h
    simp only [ite_eq_left hq]
    split_ifs <;> first | rfl | omega
  · simp only [ite_eq_right hq]

end Frame

#verify_clean mulCells_pre
#verify_clean mulOut_off
#verify_clean mulOut_clrN

end FormalRV.Audit.SharedGadgets.Driver
