import FormalRV.QParamSpec.Basis.Arithmetic.CarryAddBridge
import FormalRV.Examples.MeasAdder.State

/-!
# The measured adder's labels, register by register

The basis labels that the measured adder's command (`Command.adderCom`) passes through, written as
three registers over a rest label (`regLab`): the addend on `[aB, aB + n)`, the target on
`[bB, bB + L)`, the carries on `[cB, cB + L - 1)`.  A gate reads and writes one register cell
(`regLab_a`, `upd_a`, ...), so a cell of the adder moves one stage label to the next by index
arithmetic on single registers.  With `κ = carryAtB X Y` the ripple carries of the addend word `X`
and the target word `Y`:

* forward sweep and tail (`fwdLab pa pb pc`): addend cells below `pa` hold `X ⊕ κ`, target cells
  below `pb` hold `Y ⊕ κ`, carry cells below `pc` hold the next carry `κ (i + 1)`;
* after the cascade (`revLab p pc`): addend cells below `p` hold `X ⊕ κ`, target cells below `p`
  hold `X ⊕ Y` and the others the sum bits `(X + Y).testBit`.

At every measured release the carry cell holds its release's phase predicate (`tail_release`,
`rev_release`, `rev_release0`), so the phase fix cancels.  Boolean algebra only.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.MeasAdder

open FormalRV.Framework
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_succ maj3B testBit_add_eq_carry_xor)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA)

section Registers

variable (aB bB cB n L : Nat)

/-- Three registers written over a rest label `f`: the addend `a` on `[aB, aB + n)`, the target
`b` on `[bB, bB + L)`, the carries `c` on `[cB, cB + L - 1)`. -/
def regLab (f a b c : Nat → Bool) : Nat → Bool := fun w ↦
  if aB ≤ w ∧ w < aB + n then a (w - aB)
  else if bB ≤ w ∧ w < bB + L then b (w - bB)
  else if cB ≤ w ∧ w < cB + (L - 1) then c (w - cB)
  else f w

/-- The three registers are disjoint. -/
structure Sep : Prop where
  ab : aB + n ≤ bB ∨ bB + L ≤ aB
  ac : aB + n ≤ cB ∨ cB + (L - 1) ≤ aB
  bc : bB + L ≤ cB ∨ cB + (L - 1) ≤ bB

variable {aB bB cB n L} {f a b c : Nat → Bool}

theorem regLab_a {i : Nat} (hi : i < n) : regLab aB bB cB n L f a b c (aB + i) = a i := by
  simp [regLab, hi]

theorem regLab_b (hs : Sep aB bB cB n L) {j : Nat} (hj : j < L) :
    regLab aB bB cB n L f a b c (bB + j) = b j := by
  have := hs.ab
  unfold regLab
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem regLab_c (hs : Sep aB bB cB n L) {j : Nat} (hj : j < L - 1) :
    regLab aB bB cB n L f a b c (cB + j) = c j := by
  have := hs.ac
  have := hs.bc
  unfold regLab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem regLab_a0 (h : 0 < n) : regLab aB bB cB n L f a b c aB = a 0 := regLab_a (i := 0) h

theorem regLab_b0 (hs : Sep aB bB cB n L) (h : 0 < L) : regLab aB bB cB n L f a b c bB = b 0 :=
  regLab_b (j := 0) hs h

theorem regLab_c0 (hs : Sep aB bB cB n L) (h : 0 < L - 1) :
    regLab aB bB cB n L f a b c cB = c 0 :=
  regLab_c (j := 0) hs h

/-- off the registers the label is the rest label -/
theorem regLab_off {w : Nat} (ha : w < aB ∨ aB + n ≤ w) (hb : w < bB ∨ bB + L ≤ w)
    (hc : w < cB ∨ cB + (L - 1) ≤ w) : regLab aB bB cB n L f a b c w = f w := by
  unfold regLab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem upd_a {i : Nat} (hi : i < n) (v : Bool) :
    update (regLab aB bB cB n L f a b c) (aB + i) v =
      regLab aB bB cB n L f (update a i v) b c := by
  funext w
  simp only [regLab, update]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem upd_b (hs : Sep aB bB cB n L) {j : Nat} (hj : j < L) (v : Bool) :
    update (regLab aB bB cB n L f a b c) (bB + j) v =
      regLab aB bB cB n L f a (update b j v) c := by
  have := hs.ab
  funext w
  simp only [regLab, update]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem upd_c (hs : Sep aB bB cB n L) {j : Nat} (hj : j < L - 1) (v : Bool) :
    update (regLab aB bB cB n L f a b c) (cB + j) v =
      regLab aB bB cB n L f a b (update c j v) := by
  have := hs.ac
  have := hs.bc
  funext w
  simp only [regLab, update]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem upd_c0 (hs : Sep aB bB cB n L) (h : 0 < L - 1) (v : Bool) :
    update (regLab aB bB cB n L f a b c) cB v = regLab aB bB cB n L f a b (update c 0 v) :=
  upd_c (j := 0) hs h v

/-- a write off the registers is a write of the rest label -/
theorem upd_off {w : Nat} (ha : w < aB ∨ aB + n ≤ w) (hb : w < bB ∨ bB + L ≤ w)
    (hc : w < cB ∨ cB + (L - 1) ≤ w) (v : Bool) :
    update (regLab aB bB cB n L f a b c) w v = regLab aB bB cB n L (update f w v) a b c := by
  funext u
  simp only [regLab, update]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- a label is its own registers over itself -/
theorem regLab_self (F : Nat → Bool) :
    regLab aB bB cB n L F (fun i ↦ F (aB + i)) (fun j ↦ F (bB + j)) (fun j ↦ F (cB + j)) = F := by
  funext w
  simp only [regLab]
  split_ifs <;> first | rfl | (congr 1; omega)

/-- a label reads its registers only below their widths -/
theorem regLab_congr {a' b' c' : Nat → Bool} (ha : ∀ i, i < n → a i = a' i)
    (hb : ∀ j, j < L → b j = b' j) (hc : ∀ j, j < L - 1 → c j = c' j) :
    regLab aB bB cB n L f a b c = regLab aB bB cB n L f a' b' c' := by
  funext w
  simp only [regLab]
  split_ifs
  · exact ha _ (by omega)
  · exact hb _ (by omega)
  · exact hc _ (by omega)
  · rfl

end Registers

/-! ## The stage registers -/

section Stages

variable (X Y : Nat)

/-- addend cells below `p` hold `X ⊕ κ` -/
def sA (p i : Nat) : Bool := if i < p then xor (X.testBit i) (carryAtB X Y i) else X.testBit i

/-- target cells below `p` hold `Y ⊕ κ` -/
def sB (p i : Nat) : Bool := if i < p then xor (Y.testBit i) (carryAtB X Y i) else Y.testBit i

/-- carry cells below `p` hold the next carry -/
def sC (p i : Nat) : Bool := if i < p then carryAtB X Y (i + 1) else false

/-- after the cascade: target cells below `p` hold `X ⊕ Y`, the others the sum bits -/
def uB (p i : Nat) : Bool := if i < p then xor (X.testBit i) (Y.testBit i) else (X + Y).testBit i

/-- the cascade's target: cells below `m` take the addend cell's bit -/
def casB (a b : Nat → Bool) (m i : Nat) : Bool := if i < m then xor (b i) (a i) else b i

variable {X Y}

theorem sA_lt {p i : Nat} (h : i < p) : sA X Y p i = xor (X.testBit i) (carryAtB X Y i) :=
  ite_eq_left h
theorem sA_ge {p i : Nat} (h : p ≤ i) : sA X Y p i = X.testBit i := ite_eq_right (by omega)
theorem sB_lt {p i : Nat} (h : i < p) : sB X Y p i = xor (Y.testBit i) (carryAtB X Y i) :=
  ite_eq_left h
theorem sB_ge {p i : Nat} (h : p ≤ i) : sB X Y p i = Y.testBit i := ite_eq_right (by omega)
theorem sC_lt {p i : Nat} (h : i < p) : sC X Y p i = carryAtB X Y (i + 1) := ite_eq_left h
theorem sC_ge {p i : Nat} (h : p ≤ i) : sC X Y p i = false := ite_eq_right (by omega)
theorem uB_lt {p i : Nat} (h : i < p) : uB X Y p i = xor (X.testBit i) (Y.testBit i) :=
  ite_eq_left h
theorem uB_ge {p i : Nat} (h : p ≤ i) : uB X Y p i = (X + Y).testBit i := ite_eq_right (by omega)

theorem sA_zero : sA X Y 0 = X.testBit := by funext i; simp [sA]
theorem sB_zero : sB X Y 0 = Y.testBit := by funext i; simp [sB]
theorem sC_zero : sC X Y 0 = fun _ ↦ false := by funext i; simp [sC]
theorem uB_zero : uB X Y 0 = (X + Y).testBit := by funext i; simp [uB]

/-- the carry into bit `0` is clear, so the first cell's stages start at `1` -/
theorem sA_one : sA X Y 1 = sA X Y 0 := by
  funext i
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [sA]
  · simp [sA, show ¬ i < 1 by omega]

theorem sB_one : sB X Y 1 = sB X Y 0 := by
  funext i
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [sB]
  · simp [sB, show ¬ i < 1 by omega]

theorem uB_one : uB X Y 1 = uB X Y 0 := by
  funext i
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp only [uB, Nat.lt_irrefl, ite_false, Nat.zero_lt_one, ite_true,
      testBit_add_eq_carry_xor, FormalRV.QParamSpec.BasisCarryTree.carryAtB_zero,
      Bool.false_xor]
  · simp [uB, show ¬ i < 1 by omega]

theorem casB_zero (a b : Nat → Bool) : casB a b 0 = b := by funext i; simp [casB]

/-- one more addend cell takes its carry -/
theorem sA_step (p : Nat) :
    update (sA X Y p) p (xor (sA X Y p p) (carryAtB X Y p)) = sA X Y (p + 1) := by
  funext i
  by_cases h : i = p
  · subst h
    simp [update, sA]
  · simp only [update, h, ite_false, sA]
    split_ifs <;> first | rfl | omega

theorem sB_step (p : Nat) :
    update (sB X Y p) p (xor (sB X Y p p) (carryAtB X Y p)) = sB X Y (p + 1) := by
  funext i
  by_cases h : i = p
  · subst h
    simp [update, sB]
  · simp only [update, h, ite_false, sB]
    split_ifs <;> first | rfl | omega

theorem sC_step (k : Nat) : update (sC X Y k) k (carryAtB X Y (k + 1)) = sC X Y (k + 1) := by
  funext i
  by_cases h : i = k
  · subst h
    simp [update, sC]
  · simp only [update, h, ite_false, sC]
    split_ifs <;> first | rfl | omega

/-- a released carry cell is clear -/
theorem sC_drop (j : Nat) : update (sC X Y (j + 1)) j false = sC X Y j := by
  funext i
  by_cases h : i = j
  · subst h
    simp [update, sC]
  · simp only [update, h, ite_false, sC]
    split_ifs <;> first | rfl | omega

/-- the reverse sweep restores an addend cell -/
theorem sA_unstep (p : Nat) :
    update (sA X Y (p + 1)) p (xor (sA X Y (p + 1) p) (carryAtB X Y p)) = sA X Y p := by
  funext i
  by_cases h : i = p
  · subst h
    simp [update, sA]
  · simp only [update, h, ite_false, sA]
    split_ifs <;> first | rfl | omega

/-- the comparator's reverse sweep restores a target cell -/
theorem sB_unstep (p : Nat) :
    update (sB X Y (p + 1)) p (xor (sB X Y (p + 1) p) (carryAtB X Y p)) = sB X Y p := by
  funext i
  by_cases h : i = p
  · subst h
    simp [update, sB]
  · simp only [update, h, ite_false, sB]
    split_ifs <;> first | rfl | omega

/-- ...and writes a sum bit -/
theorem uB_unstep (p : Nat) :
    update (uB X Y (p + 1)) p (xor (uB X Y (p + 1) p) (carryAtB X Y p)) = uB X Y p := by
  funext i
  by_cases h : i = p
  · subst h
    simp only [update, ite_true, uB, Nat.lt_succ_self, Nat.lt_irrefl, ite_false,
      testBit_add_eq_carry_xor]
    cases X.testBit i <;> cases Y.testBit i <;> cases carryAtB X Y i <;> rfl
  · simp only [update, h, ite_false, uB]
    split_ifs <;> first | rfl | omega

theorem casB_step (a b : Nat → Bool) (m : Nat) :
    update (casB a b m) m (xor (casB a b m m) (a m)) = casB a b (m + 1) := by
  funext i
  by_cases h : i = m
  · subst h
    simp [update, casB]
  · simp only [update, h, ite_false, casB]
    split_ifs <;> first | rfl | omega

/-! ## The carries the cells compute -/

/-- the first cell's carry -/
theorem first_carry : xor (sC X Y 0 0) (sA X Y 1 0 && sB X Y 1 0) = carryAtB X Y 1 := by
  rw [sC_ge le_rfl, sA_lt Nat.zero_lt_one, sB_lt Nat.zero_lt_one, carryAtB_succ]
  simp only [FormalRV.QParamSpec.BasisCarryTree.carryAtB_zero, maj3B]
  cases X.testBit 0 <;> cases Y.testBit 0 <;> rfl

/-- a forward cell's carry: `MAJ` computed as `((x ⊕ κ) ∧ (y ⊕ κ)) ⊕ κ` -/
theorem fwd_carry {k p : Nat} (hk : 1 ≤ k) (hp : k < p) :
    xor (xor (sC X Y k k) (sA X Y p k && sB X Y p k)) (sC X Y k (k - 1)) =
      carryAtB X Y (k + 1) := by
  rw [sC_ge le_rfl, sA_lt hp, sB_lt hp, sC_lt (by omega : k - 1 < k), Nat.sub_add_cancel hk,
    carryAtB_succ]
  unfold maj3B
  cases X.testBit k <;> cases Y.testBit k <;> cases carryAtB X Y k <;> rfl

/-- a tail cell's carry: above the addend the ripple is a half adder -/
theorem tail_carry {p : Nat} (hX : X.testBit p = false) :
    xor (xor (sC X Y p p) (carryAtB X Y p && xor (sB X Y p p) (carryAtB X Y p)))
      (carryAtB X Y p) = carryAtB X Y (p + 1) := by
  rw [sC_ge le_rfl, sB_ge le_rfl, carryAtB_succ, hX]
  unfold maj3B
  cases Y.testBit p <;> cases carryAtB X Y p <;> rfl

/-- a tail release: the carry cell holds `c (j - 1) ∧ b j`, the phase of `CZ(c (j - 1), b j)` -/
theorem tail_release {j L : Nat} (hjL : j < L) (hX : X.testBit j = false) :
    xor (carryAtB X Y (j + 1)) (carryAtB X Y j) = (carryAtB X Y j && sB X Y L j) := by
  rw [sB_lt hjL, carryAtB_succ, hX]
  unfold maj3B
  cases Y.testBit j <;> cases carryAtB X Y j <;> rfl

/-- a forward release: the carry cell holds `a i ∧ b i`, the phase of `CZ(a, b)` -/
theorem fwd_release {i q : Nat} (hq : i < q) :
    xor (carryAtB X Y (i + 1)) (carryAtB X Y i) = (sA X Y q i && sB X Y q i) := by
  rw [sA_lt hq, sB_lt hq, carryAtB_succ]
  unfold maj3B
  cases X.testBit i <;> cases Y.testBit i <;> cases carryAtB X Y i <;> rfl

/-- a reverse release: the carry cell holds `a i ∧ ¬b i`, the phase of `X b; CZ(a, b); X b` -/
theorem rev_release {i q : Nat} (hq : i < q) :
    xor (carryAtB X Y (i + 1)) (carryAtB X Y i) = (sA X Y q i && !uB X Y q i) := by
  rw [sA_lt hq, uB_lt hq, carryAtB_succ]
  unfold maj3B
  cases X.testBit i <;> cases Y.testBit i <;> cases carryAtB X Y i <;> rfl

/-- the first reverse release, at bit `0` -/
theorem rev_release0 {q : Nat} (hq : 0 < q) : carryAtB X Y 1 = (sA X Y q 0 && !uB X Y q 0) := by
  rw [sA_lt hq, uB_lt hq, carryAtB_succ]
  simp only [FormalRV.QParamSpec.BasisCarryTree.carryAtB_zero, maj3B]
  cases X.testBit 0 <;> cases Y.testBit 0 <;> rfl

/-- the cascade leaves the reverse sweep's target -/
theorem cas_uB {n L i : Nat} (hX : ∀ i, n ≤ i → X.testBit i = false) (hi : i < L) :
    casB (sA X Y n) (sB X Y L) n i = uB X Y n i := by
  unfold casB
  by_cases h : i < n
  · rw [ite_eq_left h, sA_lt h, sB_lt (by omega), uB_lt h]
    cases X.testBit i <;> cases Y.testBit i <;> cases carryAtB X Y i <;> rfl
  · rw [ite_eq_right h, sB_lt hi, uB_ge (by omega),
      testBit_add_eq_carry_xor, hX i (by omega)]
    cases Y.testBit i <;> cases carryAtB X Y i <;> rfl

end Stages

/-! ## The stage labels -/

section Labels

variable (aB bB cB n L : Nat) (X Y : Nat)

/-- the forward sweep's and the tail's labels -/
def fwdLab (f : Nat → Bool) (pa pb pc : Nat) : Nat → Bool :=
  regLab aB bB cB n L f (sA X Y pa) (sB X Y pb) (sC X Y pc)

/-- the reverse sweep's labels -/
def revLab (f : Nat → Bool) (p pc : Nat) : Nat → Bool :=
  regLab aB bB cB n L f (sA X Y p) (uB X Y p) (sC X Y pc)

end Labels


/-! ## One cell, one stage -/

section Cells

variable {aB bB cB n L : Nat} {X Y : Nat} (f : Nat → Bool)

/-- the simp set that pushes a cell's reads and writes into the registers -/
macro "reg_simp" hs:term : tactic => `(tactic| simp (disch := omega) only [regLab_a0,
  regLab_b0 $hs, regLab_c0 $hs, upd_c0 $hs, regLab_a, regLab_b $hs, regLab_c $hs, upd_a,
  upd_b $hs, upd_c $hs, update_eq, update_neq, update_idem])

/-- the first forward cell -/
theorem first_lab (hs : Sep aB bB cB n L) (hn : 2 ≤ n) (hnL : n < L) :
    cxA cB (bB + 1) (cxA cB (aB + 1) (ccxA aB bB cB (fwdLab aB bB cB n L X Y f 1 1 0))) =
      fwdLab aB bB cB n L X Y f 2 2 1 := by
  unfold fwdLab cxA ccxA
  reg_simp hs
  rw [first_carry, sA_step, sB_step, sC_step]

/-- an interior forward cell -/
theorem int_lab (hs : Sep aB bB cB n L) {k : Nat} (hk : 1 ≤ k) (hkn : k + 1 < n) (hnL : n < L) :
    cxA (cB + k) (bB + (k + 1)) (cxA (cB + k) (aB + (k + 1)) (cxA (cB + (k - 1)) (cB + k)
      (ccxA (aB + k) (bB + k) (cB + k) (fwdLab aB bB cB n L X Y f (k + 1) (k + 1) k)))) =
      fwdLab aB bB cB n L X Y f (k + 1 + 1) (k + 1 + 1) (k + 1) := by
  unfold fwdLab cxA ccxA
  reg_simp hs
  rw [fwd_carry hk (Nat.lt_succ_self k), sA_step, sB_step, sC_step]

/-- the last forward cell: the carry out of the addend's top bit -/
theorem last_lab (hs : Sep aB bB cB n L) (hn : 2 ≤ n) (hnL : n < L) :
    cxA (cB + (n - 1 - 1)) (cB + (n - 1)) (ccxA (aB + (n - 1)) (bB + (n - 1)) (cB + (n - 1))
      (fwdLab aB bB cB n L X Y f n n (n - 1))) = fwdLab aB bB cB n L X Y f n n n := by
  unfold fwdLab cxA ccxA
  reg_simp hs
  rw [fwd_carry (by omega : 1 ≤ n - 1) (by omega : n - 1 < n), sC_step,
    Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-- a tail cell, the half adder of bit `p` -/
theorem tail_lab (hs : Sep aB bB cB n L) {p : Nat} (hp : n ≤ p) (hpL : p + 1 < L) (hn : 2 ≤ n)
    (hX : X.testBit p = false) :
    cxA (cB + (p - 1)) (cB + p) (ccxA (cB + (p - 1)) (bB + p) (cB + p)
      (cxA (cB + (p - 1)) (bB + p) (fwdLab aB bB cB n L X Y f n p p))) =
      fwdLab aB bB cB n L X Y f n (p + 1) (p + 1) := by
  unfold fwdLab cxA ccxA
  reg_simp hs
  rw [sC_lt (by omega : p - 1 < p), Nat.sub_add_cancel (by omega : 1 ≤ p), tail_carry hX,
    sB_step, sC_step]

/-- the target's top bit -/
theorem top_lab (hs : Sep aB bB cB n L) (hn : 2 ≤ n) (hnL : n < L) :
    cxA (cB + (L - 2)) (bB + (L - 1)) (fwdLab aB bB cB n L X Y f n (L - 1) (L - 1)) =
      fwdLab aB bB cB n L X Y f n L (L - 1) := by
  unfold fwdLab cxA
  reg_simp hs
  rw [sC_lt (by omega : L - 2 < L - 1), show L - 2 + 1 = L - 1 by omega, sB_step,
    Nat.sub_add_cancel (by omega : 1 ≤ L)]

/-- before a tail release at bit `j` -/
theorem tailPre_lab (hs : Sep aB bB cB n L) {j : Nat} (hj : 1 ≤ j) (hjL : j + 1 < L) :
    cxA (cB + (j - 1)) (cB + j) (fwdLab aB bB cB n L X Y f n L (j + 1)) =
      regLab aB bB cB n L f (sA X Y n) (sB X Y L)
        (update (sC X Y (j + 1)) j (xor (carryAtB X Y (j + 1)) (carryAtB X Y j))) := by
  unfold fwdLab cxA
  reg_simp hs
  rw [sC_lt (Nat.lt_succ_self j), sC_lt (by omega : j - 1 < j + 1), Nat.sub_add_cancel hj]

/-- a cascade cell -/
theorem cas_lab (hs : Sep aB bB cB n L) {m : Nat} (hm : m < n) (hnL : n < L)
    (a b c : Nat → Bool) :
    cxA (aB + m) (bB + m) (regLab aB bB cB n L f a (casB a b m) c) =
      regLab aB bB cB n L f a (casB a b (m + 1)) c := by
  unfold cxA
  reg_simp hs
  rw [casB_step]

/-- the cascade's end is the reverse sweep's start -/
theorem casEnd_lab (hX : ∀ i, n ≤ i → X.testBit i = false) :
    regLab aB bB cB n L f (sA X Y n) (casB (sA X Y n) (sB X Y L) n) (sC X Y n) =
      revLab aB bB cB n L X Y f n n := by
  unfold revLab
  exact regLab_congr (fun _ _ ↦ rfl) (fun _ hj ↦ cas_uB hX hj) (fun _ _ ↦ rfl)

/-- before the last reverse release, at bit `i = n - 1` (here `n = i + 1`) -/
theorem revLastPre_lab {i : Nat} (hs : Sep aB bB cB (i + 1) L) (hi : 1 ≤ i) (hiL : i + 1 < L) :
    cxA (cB + (i - 1)) (cB + i) (revLab aB bB cB (i + 1) L X Y f (i + 1) (i + 1)) =
      regLab aB bB cB (i + 1) L f (sA X Y (i + 1)) (uB X Y (i + 1))
        (update (sC X Y (i + 1)) i (xor (carryAtB X Y (i + 1)) (carryAtB X Y i))) := by
  unfold revLab cxA
  reg_simp hs
  rw [sC_lt (Nat.lt_succ_self i), sC_lt (by omega : i - 1 < i + 1), Nat.sub_add_cancel hi]

/-- before an interior reverse release, at bit `i` -/
theorem revIntPre_lab (hs : Sep aB bB cB n L) {i : Nat} (hi : 1 ≤ i) (hin : i + 2 ≤ n)
    (hnL : n < L) :
    cxA (cB + (i - 1)) (cB + i) (cxA (cB + i) (aB + (i + 1)) (cxA (cB + i) (bB + (i + 1))
      (revLab aB bB cB n L X Y f (i + 1 + 1) (i + 1)))) =
      regLab aB bB cB n L f (sA X Y (i + 1)) (uB X Y (i + 1))
        (update (sC X Y (i + 1)) i (xor (carryAtB X Y (i + 1)) (carryAtB X Y i))) := by
  unfold revLab cxA
  reg_simp hs
  rw [sC_lt (Nat.lt_succ_self i), sC_lt (by omega : i - 1 < i + 1), Nat.sub_add_cancel hi,
    uB_unstep, sA_unstep]

/-- before the first reverse release, at bit `0` -/
theorem revFirstPre_lab (hs : Sep aB bB cB n L) (hn : 2 ≤ n) (hnL : n < L) :
    cxA cB (aB + 1) (cxA cB (bB + 1) (revLab aB bB cB n L X Y f (1 + 1) 1)) =
      revLab aB bB cB n L X Y f 1 1 := by
  unfold revLab cxA
  reg_simp hs
  rw [sC_lt Nat.zero_lt_one, uB_unstep, sA_unstep]

end Cells

end FormalRV.Audit.Shared.MeasAdder
