import FormalRV.QParamSpec.Hoare.KrausWords

/-!
# The words of a table lookup

The lookups of `IonQ.prog` (`iqQrom2`, two output registers from the tables `Tx` and `Ty`;
`iqQrom1`, one register from `T3`) write, under a control, the tables' entries at the value of the
address wires, and record the outcomes of the measurements that release their ancillas.  This
module holds their words, for the proof on Kraus operators (`Exact/Lookup`) and for the run by
the reference interpreter (`Run/Lookup`) alike.

* `bitsVal`: the value of the address wires; `xorWord`: two registers XORed by two numbers under
  a bit (a register of width `0` is no register: the lookup of one table);
* `lookWord tx ty d n1 n2 addrB o1 o2 ctl cb o f`: the outputs XORed by `tx a` and `ty a`, `a`
  the address, when the control is set, the lookup's `2^d − 1` records set to the outcomes `o`;
  `QromPre`, the words with the ancillas and the records clear;
* `look_step_word`: one level of the lookup on words, the half of the table above the top
  address wire and the half below, each under the AND held in the ancilla;
* `xorWord_bit1`, `xorWord_bit2`, `lookWord_zero`: the lookup of no address wire, one `CX` under
  a table bit after the other;
* `bitsVal_eq_mod`, `bitsVal_lt`, `testBit_bitsVal`, `bitsVal_low`: the bits of an address.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Framework
open FormalRV.QParamSpec.Hoare (Word)

/-- The value of the `d` wires from `b` of a word. -/
def bitsVal (f : Word) (b : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => bitsVal f b d + (if f (b + d) = true then 2 ^ d else 0)

/-- Two registers, of `n1` and `n2` wires, XORed by the low bits of `tx` and `ty` when `c` is
set. -/
def xorWord (c : Bool) (o1 o2 n1 n2 tx ty : Nat) (f : Word) : Word := fun w ↦
  if o1 ≤ w ∧ w < o1 + n1 then xor (f w) (c && tx.testBit (w - o1))
  else if o2 ≤ w ∧ w < o2 + n2 then xor (f w) (c && ty.testBit (w - o2))
  else f w

/-- **A lookup on words**: the two output registers XORed by the tables' entries at the address
when the control is set, the lookup's records set to the outcomes `o`. -/
def lookWord (tx ty : Nat → Nat) (d n1 n2 addrB o1 o2 ctl cb : Nat) (o : Nat → Bool)
    (f : Word) : Word := fun w ↦
  if cb ≤ w ∧ w < cb + (2 ^ d - 1) then o (w - cb)
  else xorWord (f ctl) o1 o2 n1 n2 (tx (bitsVal f addrB d)) (ty (bitsVal f addrB d)) f w

/-- The lookup's precondition: its ancillas and its records are clear. -/
def QromPre (d ancB cb : Nat) (f : Word) : Prop :=
  (∀ i < d, f (ancB + i) = false) ∧ ∀ j < 2 ^ d - 1, f (cb + j) = false

/-- Off the two registers the word is kept. -/
theorem xorWord_off {c : Bool} {o1 o2 n1 n2 tx ty : Nat} (f : Word) {w : Nat}
    (h1 : ¬ (o1 ≤ w ∧ w < o1 + n1)) (h2 : ¬ (o2 ≤ w ∧ w < o2 + n2)) :
    xorWord c o1 o2 n1 n2 tx ty f w = f w := by
  simp only [xorWord]
  rw [if_neg h1, if_neg h2]

/-- Registers of no wire: no change. -/
theorem xorWord_zero (c : Bool) (o1 o2 tx ty : Nat) (f : Word) :
    xorWord c o1 o2 0 0 tx ty f = f :=
  funext fun _ ↦ xorWord_off f (by omega) (by omega)

/-- **One more wire of the first register**: a `CX` from the control when the bit of `tx` is
set. -/
theorem xorWord_bit1 {o1 o2 m1 m2 ctl tx ty : Nat} (f : Word)
    (hc1 : ctl < o1 ∨ o1 + (m1 + 1) ≤ ctl) (hc2 : ctl < o2 ∨ o2 + m2 ≤ ctl)
    (h12 : o1 + (m1 + 1) ≤ o2 ∨ o2 + m2 ≤ o1) :
    (if tx.testBit m1 = true then
        update (xorWord (f ctl) o1 o2 m1 m2 tx ty f) (o1 + m1)
          (xor (xorWord (f ctl) o1 o2 m1 m2 tx ty f (o1 + m1))
            (xorWord (f ctl) o1 o2 m1 m2 tx ty f ctl))
      else xorWord (f ctl) o1 o2 m1 m2 tx ty f) =
      xorWord (f ctl) o1 o2 (m1 + 1) m2 tx ty f := by
  have hG : ∀ w, ¬ (o1 ≤ w ∧ w < o1 + m1) → ¬ (o2 ≤ w ∧ w < o2 + m2) →
      xorWord (f ctl) o1 o2 m1 m2 tx ty f w = f w := fun w a b ↦ xorWord_off f a b
  funext w
  by_cases hw : w = o1 + m1
  · subst hw
    have e1 : xorWord (f ctl) o1 o2 (m1 + 1) m2 tx ty f (o1 + m1) =
        xor (f (o1 + m1)) (f ctl && tx.testBit m1) := by
      simp only [xorWord]
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [e1]
    by_cases hb : tx.testBit m1 = true
    · rw [if_pos hb, update_eq, hG _ (by omega) (by omega), hG _ (by omega) (by omega), hb,
        Bool.and_true]
    · rw [if_neg hb, hG _ (by omega) (by omega)]
      rw [Bool.not_eq_true] at hb
      rw [hb, Bool.and_false, Bool.xor_false]
  · have e1 : xorWord (f ctl) o1 o2 (m1 + 1) m2 tx ty f w =
        xorWord (f ctl) o1 o2 m1 m2 tx ty f w := by
      simp only [xorWord]
      by_cases h : o1 ≤ w ∧ w < o1 + m1
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e1]
    split_ifs
    · rw [update_neq _ _ _ _ hw]
    · rfl

/-- **One more wire of the second register**: a `CX` from the control when the bit of `ty` is
set. -/
theorem xorWord_bit2 {o1 o2 m1 m2 ctl tx ty : Nat} (f : Word)
    (hc1 : ctl < o1 ∨ o1 + m1 ≤ ctl) (hc2 : ctl < o2 ∨ o2 + (m2 + 1) ≤ ctl)
    (h12 : o1 + m1 ≤ o2 ∨ o2 + (m2 + 1) ≤ o1) :
    (if ty.testBit m2 = true then
        update (xorWord (f ctl) o1 o2 m1 m2 tx ty f) (o2 + m2)
          (xor (xorWord (f ctl) o1 o2 m1 m2 tx ty f (o2 + m2))
            (xorWord (f ctl) o1 o2 m1 m2 tx ty f ctl))
      else xorWord (f ctl) o1 o2 m1 m2 tx ty f) =
      xorWord (f ctl) o1 o2 m1 (m2 + 1) tx ty f := by
  have hG : ∀ w, ¬ (o1 ≤ w ∧ w < o1 + m1) → ¬ (o2 ≤ w ∧ w < o2 + m2) →
      xorWord (f ctl) o1 o2 m1 m2 tx ty f w = f w := fun w a b ↦ xorWord_off f a b
  funext w
  by_cases hw : w = o2 + m2
  · subst hw
    have e1 : xorWord (f ctl) o1 o2 m1 (m2 + 1) tx ty f (o2 + m2) =
        xor (f (o2 + m2)) (f ctl && ty.testBit m2) := by
      simp only [xorWord]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    rw [e1]
    by_cases hb : ty.testBit m2 = true
    · rw [if_pos hb, update_eq, hG _ (by omega) (by omega), hG _ (by omega) (by omega), hb,
        Bool.and_true]
    · rw [if_neg hb, hG _ (by omega) (by omega)]
      rw [Bool.not_eq_true] at hb
      rw [hb, Bool.and_false, Bool.xor_false]
  · have e1 : xorWord (f ctl) o1 o2 m1 (m2 + 1) tx ty f w =
        xorWord (f ctl) o1 o2 m1 m2 tx ty f w := by
      simp only [xorWord]
      by_cases h1 : o1 ≤ w ∧ w < o1 + m1
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h : o2 ≤ w ∧ w < o2 + m2
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [e1]
    split_ifs
    · rw [update_neq _ _ _ _ hw]
    · rfl

/-- The lookup's word off its records and its outputs. -/
theorem lookWord_frame {tx ty : Nat → Nat} {d n1 n2 addrB o1 o2 ctl cb : Nat} (o : Nat → Bool)
    (f : Word) {w : Nat} (hr : ¬ (cb ≤ w ∧ w < cb + (2 ^ d - 1))) (h1 : ¬ (o1 ≤ w ∧ w < o1 + n1))
    (h2 : ¬ (o2 ≤ w ∧ w < o2 + n2)) :
    lookWord tx ty d n1 n2 addrB o1 o2 ctl cb o f w = f w := by
  simp only [lookWord, xorWord]
  rw [if_neg hr, if_neg h1, if_neg h2]

/-- The lookup's word reads its outcomes on its records only. -/
theorem lookWord_congr {tx ty : Nat → Nat} {d n1 n2 addrB o1 o2 ctl cb : Nat}
    {o o' : Nat → Bool} (h : ∀ j < 2 ^ d - 1, o j = o' j) (f : Word) :
    lookWord tx ty d n1 n2 addrB o1 o2 ctl cb o f =
      lookWord tx ty d n1 n2 addrB o1 o2 ctl cb o' f := by
  funext w
  simp only [lookWord]
  split_ifs with hw
  · exact h _ (by omega)
  · rfl

/-- **The lookup of no address wire**: the tables' first entries under the control. -/
theorem lookWord_zero (tx ty : Nat → Nat) (n1 n2 addrB o1 o2 ctl cb : Nat) (o : Nat → Bool)
    (f : Word) :
    lookWord tx ty 0 n1 n2 addrB o1 o2 ctl cb o f =
      xorWord (f ctl) o1 o2 n1 n2 (tx 0) (ty 0) f := by
  funext w
  simp only [lookWord, bitsVal, Nat.pow_zero, Nat.sub_self, Nat.add_zero]
  rw [if_neg (by omega)]

/-- The value of a register depends on its wires only. -/
theorem bitsVal_congr {f g : Word} {b : Nat} :
    ∀ d, (∀ i < d, f (b + i) = g (b + i)) → bitsVal f b d = bitsVal g b d
  | 0, _ => rfl
  | d + 1, h => by
      simp only [bitsVal]
      rw [bitsVal_congr d (fun i hi ↦ h i (by omega)), h d (by omega)]

/-- The value of a register whose wires hold the low bits of a number. -/
theorem bitsVal_eq_mod {f : Word} {b a : Nat} :
    ∀ d, (∀ i < d, f (b + i) = a.testBit i) → bitsVal f b d = a % 2 ^ d
  | 0, _ => by simp [bitsVal, Nat.mod_one]
  | d + 1, h => by
      simp only [bitsVal]
      rw [bitsVal_eq_mod d (fun i hi ↦ h i (by omega)), h d (by omega), Nat.mod_pow_succ,
        Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ d) with h0 | h1
      · simp [h0]
      · simp [h1]

/-- The value of `d` wires is below `2^d`. -/
theorem bitsVal_lt (f : Word) (b : Nat) : ∀ d, bitsVal f b d < 2 ^ d
  | 0 => by simp [bitsVal]
  | d + 1 => by
      simp only [bitsVal]
      have := bitsVal_lt f b d
      rw [pow_succ]
      split_ifs <;> omega

/-- Wire `b + i` of a register is bit `i` of its value. -/
theorem testBit_bitsVal (f : Word) (b : Nat) :
    ∀ d i, i < d → (bitsVal f b d).testBit i = f (b + i)
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | d + 1, i, h => by
      have hlt := bitsVal_lt f b d
      have e : bitsVal f b (d + 1) =
          2 ^ d * (if f (b + d) = true then 1 else 0) + bitsVal f b d := by
        simp only [bitsVal]
        split_ifs <;> ring
      rw [e, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hi : i < d
      · rw [if_pos hi, testBit_bitsVal f b d i hi]
      · rw [if_neg hi, show i = d by omega, Nat.sub_self]
        cases f (b + d) <;> simp

/-- The value of a register: its low wire, then twice the value of the rest. -/
theorem bitsVal_low (f : Word) (b : Nat) :
    ∀ d, bitsVal f b (d + 1) = (if f b = true then 1 else 0) + 2 * bitsVal f (b + 1) d
  | 0 => by simp [bitsVal]
  | d + 1 => by
      rw [bitsVal, bitsVal_low f b d, bitsVal, pow_succ, show b + (d + 1) = b + 1 + d by omega]
      split_ifs <;> ring

/-- **One level of a lookup, on words.**  `g1`: the AND of the control and the top address
wire in the ancilla; `g2`: the half of the table above (`txH`, `tyH`); `g3`: the ancilla holds
the control and the top wire clear; `g4`: the half below; `g5`: the ancilla holds the AND again.
Then the ancilla is cleared and its outcome `b` recorded: the word is the lookup's of one more
address wire, the two halves' outcomes and `b` its records. -/
theorem look_step_word {tx ty txH tyH : Nat → Nat} {e n1 n2 addrB ancB o1 o2 ctl cb Q : Nat}
    (hxH : ∀ a, txH a = tx (a + 2 ^ e)) (hyH : ∀ a, tyH a = ty (a + 2 ^ e))
    (ha : addrB + (e + 1) ≤ Q) (hn : ancB + (e + 1) ≤ Q) (hq1 : o1 + n1 ≤ Q) (hq2 : o2 + n2 ≤ Q)
    (hc : ctl < Q) (han : addrB + (e + 1) ≤ ancB ∨ ancB + (e + 1) ≤ addrB)
    (hca : ctl < addrB ∨ addrB + (e + 1) ≤ ctl) (hcn : ctl < ancB ∨ ancB + (e + 1) ≤ ctl)
    (hc1 : ctl < o1 ∨ o1 + n1 ≤ ctl) (hc2 : ctl < o2 ∨ o2 + n2 ≤ ctl)
    (hn1 : ancB + (e + 1) ≤ o1 ∨ o1 + n1 ≤ ancB) (hn2 : ancB + (e + 1) ≤ o2 ∨ o2 + n2 ≤ ancB)
    (hcb : Q ≤ cb) (h1 : addrB + (e + 1) ≤ o1 ∨ o1 + n1 ≤ addrB)
    (h2 : addrB + (e + 1) ≤ o2 ∨ o2 + n2 ≤ addrB) (h12 : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1)
    (f : Word) (fanc : f (ancB + e) = false) (oa ob : Nat → Bool) (b : Bool)
    (g1 g2 g3 g4 g5 : Word)
    (hg1 : g1 = update f (ancB + e) (xor (f (ancB + e)) (f ctl && f (addrB + e))))
    (hg2 : g2 = lookWord txH tyH e n1 n2 addrB o1 o2 (ancB + e) cb oa g1)
    (hg3 : g3 = update g2 (ancB + e) (xor (g2 (ancB + e)) (g2 ctl)))
    (hg4 : g4 = lookWord tx ty e n1 n2 addrB o1 o2 (ancB + e) (cb + 2 ^ e - 1) ob g3)
    (hg5 : g5 = update g4 (ancB + e) (xor (g4 (ancB + e)) (g4 ctl))) :
    g5 (ancB + e) = (f ctl && f (addrB + e)) ∧ g5 ctl = f ctl ∧
      g5 (addrB + e) = f (addrB + e) ∧
      ∀ w, update (update g5 (ancB + e) false) (cb + 2 ^ (e + 1) - 2) b w =
        lookWord tx ty (e + 1) n1 n2 addrB o1 o2 ctl cb
          (fun j ↦ if j < 2 ^ e - 1 then oa j
            else if j < 2 ^ (e + 1) - 2 then ob (j - (2 ^ e - 1)) else b) f w := by
  have hpw : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, Nat.mul_comm]
  have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have a1 : g1 (ancB + e) = (f ctl && f (addrB + e)) := by
    rw [hg1, update_eq, fanc, Bool.false_xor]
  have n1' : ∀ w, w ≠ ancB + e → g1 w = f w := fun w hw ↦ by rw [hg1, update_neq _ _ _ _ hw]
  have n2' : ∀ w, ¬ (cb ≤ w ∧ w < cb + (2 ^ e - 1)) → ¬ (o1 ≤ w ∧ w < o1 + n1) →
      ¬ (o2 ≤ w ∧ w < o2 + n2) → g2 w = g1 w := fun w x y z ↦ by
    rw [hg2]
    exact lookWord_frame _ _ x y z
  have n3 : ∀ w, w ≠ ancB + e → g3 w = g2 w := fun w hw ↦ by rw [hg3, update_neq _ _ _ _ hw]
  have n4 : ∀ w, ¬ (cb + 2 ^ e - 1 ≤ w ∧ w < cb + 2 ^ e - 1 + (2 ^ e - 1)) →
      ¬ (o1 ≤ w ∧ w < o1 + n1) → ¬ (o2 ≤ w ∧ w < o2 + n2) → g4 w = g3 w := fun w x y z ↦ by
    rw [hg4]
    exact lookWord_frame _ _ x y z
  have n5 : ∀ w, w ≠ ancB + e → g5 w = g4 w := fun w hw ↦ by rw [hg5, update_neq _ _ _ _ hw]
  -- a wire below the records, not the ancilla and off the outputs, is kept
  have keep : ∀ w, w < Q → w ≠ ancB + e → ¬ (o1 ≤ w ∧ w < o1 + n1) → ¬ (o2 ≤ w ∧ w < o2 + n2) →
      g1 w = f w ∧ g2 w = f w ∧ g3 w = f w ∧ g4 w = f w ∧ g5 w = f w := by
    intro w hw hwa x y
    have r1 := n1' w hwa
    have r2 := (n2' w (by omega) x y).trans r1
    have r3 := (n3 w hwa).trans r2
    have r4 := (n4 w (by omega) x y).trans r3
    exact ⟨r1, r2, r3, r4, (n5 w hwa).trans r4⟩
  have kc := keep ctl hc (by omega) (by omega) (by omega)
  have kt := keep (addrB + e) (by omega) (by omega) (by omega) (by omega)
  have a2 : g2 (ancB + e) = (f ctl && f (addrB + e)) :=
    (n2' _ (by omega) (by omega) (by omega)).trans a1
  have a3 : g3 (ancB + e) = xor (f ctl && f (addrB + e)) (f ctl) := by
    rw [hg3, update_eq, a2, kc.2.1]
  have a4 : g4 (ancB + e) = xor (f ctl && f (addrB + e)) (f ctl) :=
    (n4 _ (by omega) (by omega) (by omega)).trans a3
  have a5 : g5 (ancB + e) = (f ctl && f (addrB + e)) := by
    rw [hg5, update_eq, a4, kc.2.2.2.1]
    cases f ctl <;> cases f (addrB + e) <;> rfl
  have bv1 : bitsVal g1 addrB e = bitsVal f addrB e := bitsVal_congr e fun i hi ↦
    (keep (addrB + i) (by omega) (by omega) (by omega) (by omega)).1
  have bv3 : bitsVal g3 addrB e = bitsVal f addrB e := bitsVal_congr e fun i hi ↦
    (keep (addrB + i) (by omega) (by omega) (by omega) (by omega)).2.2.1
  refine ⟨a5, kc.2.2.2.2, kt.2.2.2.2, fun w ↦ ?_⟩
  by_cases hwr : w = cb + 2 ^ (e + 1) - 2
  · subst hwr
    rw [update_eq]
    simp only [lookWord]
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [update_neq _ _ _ _ hwr]
    by_cases hwa : w = ancB + e
    · subst hwa
      rw [update_eq, lookWord_frame _ _ (by omega) (by omega) (by omega)]
      exact fanc.symm
    · rw [update_neq _ _ _ _ hwa, n5 w hwa]
      by_cases hb1 : cb ≤ w ∧ w < cb + (2 ^ e - 1)
      · rw [n4 w (by omega) (by omega) (by omega), n3 w hwa, hg2]
        simp only [lookWord]
        rw [if_pos hb1, if_pos (by omega), if_pos (by omega)]
      · by_cases hb2 : cb + 2 ^ e - 1 ≤ w ∧ w < cb + 2 ^ e - 1 + (2 ^ e - 1)
        · rw [hg4]
          simp only [lookWord]
          rw [if_pos hb2, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
          congr 1
          omega
        · by_cases ho1 : o1 ≤ w ∧ w < o1 + n1
          · have e4 : g4 w = xor (g3 w) (g3 (ancB + e) &&
                (tx (bitsVal g3 addrB e)).testBit (w - o1)) := by
              rw [hg4]
              simp only [lookWord, xorWord]
              rw [if_neg hb2, if_pos ho1]
            have e2 : g2 w = xor (g1 w) (g1 (ancB + e) &&
                (txH (bitsVal g1 addrB e)).testBit (w - o1)) := by
              rw [hg2]
              simp only [lookWord, xorWord]
              rw [if_neg hb1, if_pos ho1]
            rw [e4, n3 w hwa, e2, n1' w hwa, a3, a1, bv3, bv1, hxH]
            simp only [lookWord, xorWord, bitsVal]
            rw [if_neg (by omega), if_pos ho1]
            cases f ctl <;> cases f (addrB + e) <;> simp
          · by_cases ho2 : o2 ≤ w ∧ w < o2 + n2
            · have e4 : g4 w = xor (g3 w) (g3 (ancB + e) &&
                  (ty (bitsVal g3 addrB e)).testBit (w - o2)) := by
                rw [hg4]
                simp only [lookWord, xorWord]
                rw [if_neg hb2, if_neg ho1, if_pos ho2]
              have e2 : g2 w = xor (g1 w) (g1 (ancB + e) &&
                  (tyH (bitsVal g1 addrB e)).testBit (w - o2)) := by
                rw [hg2]
                simp only [lookWord, xorWord]
                rw [if_neg hb1, if_neg ho1, if_pos ho2]
              rw [e4, n3 w hwa, e2, n1' w hwa, a3, a1, bv3, bv1, hyH]
              simp only [lookWord, xorWord, bitsVal]
              rw [if_neg (by omega), if_neg ho1, if_pos ho2]
              cases f ctl <;> cases f (addrB + e) <;> simp
            · rw [n4 w hb2 ho1 ho2, n3 w hwa, n2' w hb1 ho1 ho2, n1' w hwa,
                lookWord_frame _ _ (by omega) ho1 ho2]

#verify_clean xorWord_zero
#verify_clean xorWord_bit1
#verify_clean xorWord_bit2
#verify_clean lookWord_frame
#verify_clean lookWord_zero
#verify_clean lookWord_congr
#verify_clean bitsVal_congr
#verify_clean bitsVal_eq_mod
#verify_clean bitsVal_lt
#verify_clean testBit_bitsVal
#verify_clean bitsVal_low
#verify_clean look_step_word

end FormalRV.Audit.IonQ.Compilation.Exact
