import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.WireLabels
import FormalRV.Arithmetic.Adder

/-!
# Registers on consecutive wires, in closed form

A gadget that places the measured adder puts each rail on consecutive wires, and the next
statement of the gadget reads the word on other registers.  `seg b n a f` is the word `f` with
the values `a i` on the wires `b + i`, `i < n`, as a conditional on the wire.

* `seg_in`, `seg_out`, `seg_at`: a read of a segment is decided by the wire's place, so
  `simp (disch := omega) only [seg_in, seg_out]` reads a nest of segments at a wire.
* `seg_self`, `seg_congr`, `seg_one`: a segment that writes what the word holds is the word; a
  segment reads its values below its width only; a write of one wire is a segment.
* `seg_comm`, `seg_idem`: segments on disjoint wires commute, and a segment written over one on
  the same wires replaces it: a nest of segments is put in order by rewriting.
* `seg_zero`, `seg_grow_down`, `seg_grow_up`, `upd_seg_out`: a loop that writes one wire a step
  grows a segment.
* `seg_sub`: a segment written inside a segment; `wr_add`, `lab3_segPad`: the adder's registers
  when the addend is padded from a second register.
* `wr_seg`, `lab3_seg`: `wr` at the wire map `i ↦ b + i` is a segment, and the adder's three
  registers on consecutive wires (`WireLabels.lab3`) are three segments.
* `lab3_of_reads`: a word is three registers over itself, with the values it holds on them.
* `regVal b D g`: the number the register on `[b, b + D)` holds (`decodeReg` on consecutive
  wires); `regVal_testBit`, `regVal_congr`, `regVal_zero`, `regVal_succ`, `regVal_lt`,
  `regVal_eq_mod`, `regVal_low`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.MeasAdder

open FormalRV.Framework

/-- The word `f` with the values `a i` on the wires `b + i`, `i < n`. -/
def seg (b n : Nat) (a : Nat → Bool) (f : Nat → Bool) : Nat → Bool :=
  fun u ↦ if b ≤ u ∧ u < b + n then a (u - b) else f u

section Seg

variable {b n u : Nat} {a f : Nat → Bool}

theorem seg_in (h1 : b ≤ u) (h2 : u < b + n) : seg b n a f u = a (u - b) := ite_eq_left ⟨h1, h2⟩

theorem seg_out (h : u < b ∨ b + n ≤ u) : seg b n a f u = f u :=
  ite_eq_right (fun h' ↦ by omega)

theorem seg_at {i : Nat} (hi : i < n) : seg b n a f (b + i) = a i := by
  rw [seg_in (Nat.le_add_right b i) (by omega), Nat.add_sub_cancel_left]

/-- A segment that writes what the word holds is the word. -/
theorem seg_self (h : ∀ i < n, f (b + i) = a i) : seg b n a f = f := by
  funext u
  unfold seg
  split_ifs with hu
  · rw [← h (u - b) (by omega), show b + (u - b) = u by omega]
  · rfl

/-- A segment reads its values below its width only. -/
theorem seg_congr {a' : Nat → Bool} (h : ∀ i < n, a i = a' i) : seg b n a f = seg b n a' f := by
  funext u
  unfold seg
  split_ifs with hu
  · exact h _ (by omega)
  · rfl

/-- A segment changes a word wire by wire. -/
theorem seg_point {f' : Nat → Bool} (h : f u = f' u) : seg b n a f u = seg b n a f' u := by
  unfold seg
  split_ifs
  · rfl
  · exact h

/-- A write of one wire is a segment of one wire. -/
theorem seg_one (c : Nat) (v : Bool) (f : Nat → Bool) : seg c 1 (fun _ ↦ v) f = update f c v := by
  funext u
  simp only [seg, update]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A segment of no wire. -/
theorem seg_zero : seg b 0 a f = f := by
  funext u
  exact ite_eq_right (by omega)

/-- A segment of values of the wires grows downward by one write. -/
theorem seg_grow_down {φ : Nat → Bool} (hb : 1 ≤ b) :
    update (seg b n (fun j ↦ φ (b + j)) f) (b - 1) (φ (b - 1)) =
      seg (b - 1) (n + 1) (fun j ↦ φ (b - 1 + j)) f := by
  funext u
  simp only [seg, update]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- A segment grows upward by one write. -/
theorem seg_grow_up : update (seg b n a f) (b + n) (a n) = seg b (n + 1) a f := by
  funext u
  simp only [seg, update]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- A write off a segment goes to the word below it. -/
theorem upd_seg_out {w : Nat} (h : w < b ∨ b + n ≤ w) (v : Bool) :
    update (seg b n a f) w v = seg b n a (update f w v) := by
  funext u
  simp only [seg, update]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A segment written inside a segment. -/
theorem seg_sub {t m : Nat} {a' : Nat → Bool} (h : t + m ≤ n) :
    seg (b + t) m a' (seg b n a f) =
      seg b n (fun i ↦ if t ≤ i ∧ i < t + m then a' (i - t) else a i) f := by
  funext u
  simp only [seg]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- Segments on disjoint wires commute. -/
theorem seg_comm {b' n' : Nat} {a' : Nat → Bool} (h : b + n ≤ b' ∨ b' + n' ≤ b) :
    seg b n a (seg b' n' a' f) = seg b' n' a' (seg b n a f) := by
  funext u
  simp only [seg]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A segment written over a segment on the same wires. -/
theorem seg_idem {a' : Nat → Bool} : seg b n a (seg b n a' f) = seg b n a f := by
  funext u
  simp only [seg]
  split_ifs <;> rfl

end Seg

/-! ## The number a register holds -/

section RegVal

open FormalRV.Arithmetic (decodeReg decodeReg_testBit decodeReg_ext decodeReg_succ_eq
  decodeReg_lt_two_pow decodeReg_eq_mod_of_testBit)

/-- The number the register on `[b, b + D)` holds in a word. -/
def regVal (b D : Nat) (g : Nat → Bool) : Nat := decodeReg (fun i ↦ b + i) D g

theorem regVal_testBit (b : Nat) {D i : Nat} (g : Nat → Bool) (hi : i < D) :
    (regVal b D g).testBit i = g (b + i) :=
  decodeReg_testBit _ D g i hi

theorem regVal_congr {b D : Nat} {g g' : Nat → Bool} (h : ∀ i < D, g (b + i) = g' (b + i)) :
    regVal b D g = regVal b D g' :=
  decodeReg_ext _ D g g' h

theorem regVal_zero (b : Nat) (g : Nat → Bool) : regVal b 0 g = 0 := rfl

theorem regVal_succ (b D : Nat) (g : Nat → Bool) :
    regVal b (D + 1) g = regVal b D g + (if g (b + D) = true then 2 ^ D else 0) :=
  decodeReg_succ_eq _ D g

theorem regVal_lt (b D : Nat) (g : Nat → Bool) : regVal b D g < 2 ^ D :=
  decodeReg_lt_two_pow _ D g

/-- The value of a register whose wires hold the low bits of a number. -/
theorem regVal_eq_mod {b D a : Nat} {g : Nat → Bool} (h : ∀ i < D, g (b + i) = a.testBit i) :
    regVal b D g = a % 2 ^ D :=
  decodeReg_eq_mod_of_testBit _ D a g h

/-- The value of a register: its low wire, then twice the value of the rest. -/
theorem regVal_low (b : Nat) (g : Nat → Bool) :
    ∀ D, regVal b (D + 1) g = (if g b = true then 1 else 0) + 2 * regVal (b + 1) D g
  | 0 => by
      rw [regVal_succ, regVal_zero, regVal_zero]
      simp
  | D + 1 => by
      rw [regVal_succ, regVal_low b g D, regVal_succ (b + 1), pow_succ,
        show b + (D + 1) = b + 1 + D by omega]
      split_ifs <;> ring

end RegVal

/-- `wr` reads its wire map below the register's width only. -/
theorem wr_map_congr {A A' : Nat → Nat} {a f : Nat → Bool} :
    ∀ (m : Nat), (∀ i < m, A i = A' i) → wr A a m f = wr A' a m f
  | 0, _ => rfl
  | m + 1, h => by
      rw [wr, wr, wr_map_congr m (fun i hi ↦ h i (by omega)), h m (Nat.lt_succ_self m)]

/-- A register written on consecutive wires is a segment. -/
theorem wr_seg (b : Nat) (a f : Nat → Bool) : ∀ n : Nat, wr (fun i ↦ b + i) a n f = seg b n a f
  | 0 => by
      funext u
      simp [wr, seg]
  | n + 1 => by
      rw [wr, wr_seg b a f n]
      funext u
      simp only [seg, update]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- A register written in two parts. -/
theorem wr_add {A : Nat → Nat} {a f : Nat → Bool} (n1 : Nat) :
    ∀ n2 : Nat, wr A a (n1 + n2) f =
      wr (fun j ↦ A (n1 + j)) (fun j ↦ a (n1 + j)) n2 (wr A a n1 f)
  | 0 => rfl
  | n2 + 1 => by
      show update (wr A a (n1 + n2) f) (A (n1 + n2)) (a (n1 + n2)) =
        update (wr (fun j ↦ A (n1 + j)) (fun j ↦ a (n1 + j)) n2 (wr A a n1 f)) (A (n1 + n2))
          (a (n1 + n2))
      rw [wr_add n1 n2]

/-- **The adder's registers with a padded addend are four segments**: the addend's first `w`
wires from `sa`, its other `rr` wires from `sz`. -/
theorem lab3_segPad {A B C : Nat → Nat} {w rr m sa sz sb sc : Nat} {f a b c : Nat → Bool}
    (hA : ∀ i < w, A i = sa + i) (hZ : ∀ j < rr, A (w + j) = sz + j)
    (hB : ∀ i < w + rr, B i = sb + i) (hC : ∀ j < m, C j = sc + j) :
    lab3 A B C (w + rr) m f a b c =
      seg sc m c (seg sb (w + rr) b (seg sz rr (fun j ↦ a (w + j)) (seg sa w a f))) := by
  unfold lab3
  rw [wr_add (A := A) (a := a) w rr, wr_map_congr w hA, wr_map_congr rr hZ, wr_map_congr (w + rr) hB,
    wr_map_congr m hC, wr_seg, wr_seg, wr_seg, wr_seg]

/-- **The adder's three registers on consecutive wires are three segments.** -/
theorem lab3_seg {A B C : Nat → Nat} {n m sa sb sc : Nat} {f a b c : Nat → Bool}
    (hA : ∀ i < n, A i = sa + i) (hB : ∀ i < n, B i = sb + i) (hC : ∀ j < m, C j = sc + j) :
    lab3 A B C n m f a b c = seg sc m c (seg sb n b (seg sa n a f)) := by
  unfold lab3
  rw [wr_map_congr n hA, wr_map_congr n hB, wr_map_congr m hC, wr_seg, wr_seg, wr_seg]

/-- **A word is three registers over itself**, with the values it holds on them. -/
theorem lab3_of_reads {A B C : Nat → Nat} {n m : Nat} {g a b c : Nat → Bool}
    (ha : ∀ i < n, g (A i) = a i) (hb : ∀ i < n, g (B i) = b i) (hc : ∀ j < m, g (C j) = c j) :
    g = lab3 A B C n m g a b c :=
  ((lab3_congr ha hb hc).symm.trans (lab3_self g)).symm

#verify_clean seg_point
#verify_clean wr_seg
#verify_clean lab3_seg
#verify_clean lab3_segPad
#verify_clean lab3_of_reads
#verify_clean regVal_eq_mod
#verify_clean regVal_low

end FormalRV.Audit.Shared.MeasAdder
