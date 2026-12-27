import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Labels

/-!
# The measured adder's labels on three wire maps

`Labels` writes the adder's stage labels on three contiguous registers.  A placed adder has its
three rails on any wires: the addend's bit `i` on `A i`, the target's on `B i`, the carry's on
`C i`.  This module writes the same stage labels on three wire maps (`lab3`), for the adder with
no carry tail: `n` addend bits, `n` target bits, `m` carries (`n − 1` for `gidneyAddNoCarry`,
`n` when the carry out of the top bit is kept or compared).

* `wr A a m f`: the word `f` with the values `a i` written on the wires `A i`, `i < m`; reads and
  writes of a wire of the register go to the values (`wr_at`, `upd_wr_in`), others pass
  (`wr_off`, `upd_wr_out`).
* `lab3`: three registers on a rest word, for maps that are injective and pairwise disjoint
  (`Sep3`); a gate reads and writes one register cell (`lab3_a`, `upd3_a`, …).
* One cell, one stage, with the stages of `Labels` (`sA`, `sB`, `sC`, `uB`): the forward cells
  (`first3`, `int3`, `last3`), the cascade (`cas3`, `casEnd3`), the adder's reverse cells before
  their release, for any carries above the cell (`revIntPre3`, `revFirstPre3`), and the
  comparator's reverse cells, which undo the forward sweep (`cmpTopPre3`, `cmpIntPre3`,
  `cmpFirstPre3`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.MeasAdder

open FormalRV.Framework
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_succ maj3B testBit_add_eq_carry_xor)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA)

/-! ## A register on a wire map -/

/-- The word `f` with the values `a i` written on the wires `A i`, `i < m`. -/
def wr (A : Nat → Nat) (a : Nat → Bool) : Nat → (Nat → Bool) → Nat → Bool
  | 0, f => f
  | m + 1, f => update (wr A a m f) (A m) (a m)

section Wr

variable {A : Nat → Nat} {a : Nat → Bool} {f : Nat → Bool}

theorem wr_off : ∀ (m : Nat) {w : Nat}, (∀ i < m, w ≠ A i) → wr A a m f w = f w
  | 0, _, _ => rfl
  | m + 1, w, h => by
      rw [wr, update_neq _ _ _ _ (h m (Nat.lt_succ_self m))]
      exact wr_off m (fun i hi ↦ h i (by omega))

theorem wr_at : ∀ (m : Nat), (∀ i j, i < m → j < m → A i = A j → i = j) →
    ∀ i < m, wr A a m f (A i) = a i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, hinj, i, hi => by
      rw [wr]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [update_neq _ _ _ _ (fun e ↦ absurd (hinj i m hi (Nat.lt_succ_self m) e) (by omega))]
        exact wr_at m (fun i j hi hj ↦ hinj i j (by omega) (by omega)) i hi'
      · rw [update_eq]

theorem wr_congr {a' : Nat → Bool} : ∀ (m : Nat), (∀ i < m, a i = a' i) →
    wr A a m f = wr A a' m f
  | 0, _ => rfl
  | m + 1, h => by
      rw [wr, wr, wr_congr m (fun i hi ↦ h i (by omega)), h m (Nat.lt_succ_self m)]

/-- The next wire of a register written. -/
theorem wr_step (m : Nat) {v : Bool} (hv : v = a m) :
    update (wr A a m f) (A m) v = wr A a (m + 1) f := by
  subst hv
  rfl

/-- A write off the register goes to the rest word. -/
theorem upd_wr_out : ∀ (m : Nat) {w : Nat}, (∀ i < m, w ≠ A i) → ∀ v : Bool,
    update (wr A a m f) w v = wr A a m (update f w v)
  | 0, _, _, _ => rfl
  | m + 1, w, h, v => by
      rw [wr, wr, update_comm _ _ _ _ _ (Ne.symm (h m (Nat.lt_succ_self m))),
        upd_wr_out m (fun i hi ↦ h i (by omega)) v]

/-- A write on a wire of the register goes to its value. -/
theorem upd_wr_in : ∀ (m : Nat), (∀ i j, i < m → j < m → A i = A j → i = j) →
    ∀ i < m, ∀ v : Bool, update (wr A a m f) (A i) v = wr A (update a i v) m f
  | 0, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | m + 1, hinj, i, hi, v => by
      rw [wr, wr]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · have hne : A i ≠ A m :=
          fun e ↦ absurd (hinj i m hi (Nat.lt_succ_self m) e) (by omega)
        rw [update_comm _ _ _ _ _ (Ne.symm hne),
          upd_wr_in m (fun i j hi hj ↦ hinj i j (by omega) (by omega)) i hi' v,
          update_neq _ _ _ _ (by omega : m ≠ i)]
      · rw [update_idem, update_eq,
          wr_congr (a' := update a i v) i (fun j hj ↦ (update_neq _ _ _ _ (by omega)).symm)]

end Wr

/-! ## Three registers -/

/-- Three wire maps are injective on their registers and pairwise disjoint: the addend's and the
target's `n` wires, the carry's `m`. -/
structure Sep3 (A B C : Nat → Nat) (n m : Nat) : Prop where
  injA : ∀ i j, i < n → j < n → A i = A j → i = j
  injB : ∀ i j, i < n → j < n → B i = B j → i = j
  injC : ∀ i j, i < m → j < m → C i = C j → i = j
  ab : ∀ i j, i < n → j < n → A i ≠ B j
  ac : ∀ i j, i < n → j < m → A i ≠ C j
  bc : ∀ i j, i < n → j < m → B i ≠ C j

/-- Three registers written over a rest word `f`: the addend `a` on `A`, the target `b` on `B`,
the `m` carries `c` on `C`. -/
def lab3 (A B C : Nat → Nat) (n m : Nat) (f a b c : Nat → Bool) : Nat → Bool :=
  wr C c m (wr B b n (wr A a n f))

section Lab3

variable {A B C : Nat → Nat} {n m : Nat} {f a b c : Nat → Bool}

theorem lab3_a (hs : Sep3 A B C n m) {i : Nat} (hi : i < n) :
    lab3 A B C n m f a b c (A i) = a i := by
  unfold lab3
  rw [wr_off _ (fun j hj ↦ hs.ac i j hi hj), wr_off _ (fun j hj ↦ hs.ab i j hi hj),
    wr_at n hs.injA i hi]

theorem lab3_b (hs : Sep3 A B C n m) {i : Nat} (hi : i < n) :
    lab3 A B C n m f a b c (B i) = b i := by
  unfold lab3
  rw [wr_off _ (fun j hj ↦ hs.bc i j hi hj), wr_at n hs.injB i hi]

theorem lab3_c (hs : Sep3 A B C n m) {j : Nat} (hj : j < m) :
    lab3 A B C n m f a b c (C j) = c j := by
  unfold lab3
  rw [wr_at m hs.injC j hj]

theorem lab3_off {w : Nat} (ha : ∀ i < n, w ≠ A i) (hb : ∀ i < n, w ≠ B i)
    (hc : ∀ j < m, w ≠ C j) : lab3 A B C n m f a b c w = f w := by
  unfold lab3
  rw [wr_off _ hc, wr_off _ hb, wr_off _ ha]

theorem upd3_a (hs : Sep3 A B C n m) {i : Nat} (hi : i < n) (v : Bool) :
    update (lab3 A B C n m f a b c) (A i) v = lab3 A B C n m f (update a i v) b c := by
  unfold lab3
  rw [upd_wr_out _ (fun j hj ↦ hs.ac i j hi hj), upd_wr_out _ (fun j hj ↦ hs.ab i j hi hj),
    upd_wr_in n hs.injA i hi]

theorem upd3_b (hs : Sep3 A B C n m) {i : Nat} (hi : i < n) (v : Bool) :
    update (lab3 A B C n m f a b c) (B i) v = lab3 A B C n m f a (update b i v) c := by
  unfold lab3
  rw [upd_wr_out _ (fun j hj ↦ hs.bc i j hi hj), upd_wr_in n hs.injB i hi]

theorem upd3_c (hs : Sep3 A B C n m) {j : Nat} (hj : j < m) (v : Bool) :
    update (lab3 A B C n m f a b c) (C j) v = lab3 A B C n m f a b (update c j v) := by
  unfold lab3
  rw [upd_wr_in m hs.injC j hj]

/-- A write off the three registers goes to the rest word. -/
theorem upd3_off {w : Nat} (ha : ∀ i < n, w ≠ A i) (hb : ∀ i < n, w ≠ B i)
    (hc : ∀ j < m, w ≠ C j) (v : Bool) :
    update (lab3 A B C n m f a b c) w v = lab3 A B C n m (update f w v) a b c := by
  unfold lab3
  rw [upd_wr_out _ hc, upd_wr_out _ hb, upd_wr_out _ ha]

theorem lab3_congr {a' b' c' : Nat → Bool} (ha : ∀ i < n, a i = a' i) (hb : ∀ i < n, b i = b' i)
    (hc : ∀ j < m, c j = c' j) : lab3 A B C n m f a b c = lab3 A B C n m f a' b' c' := by
  unfold lab3
  rw [wr_congr n ha, wr_congr n hb, wr_congr m hc]

/-- A word is its three registers written over itself. -/
theorem lab3_self (F : Nat → Bool) :
    lab3 A B C n m F (fun i ↦ F (A i)) (fun i ↦ F (B i)) (fun j ↦ F (C j)) = F := by
  have key : ∀ (W : Nat → Nat) (k : Nat) (G : Nat → Bool), (∀ i < k, G (W i) = F (W i)) →
      wr W (fun i ↦ F (W i)) k G = G := by
    intro W k
    induction k with
    | zero => intro G _; rfl
    | succ k ih =>
        intro G hG
        rw [wr, ih G (fun i hi ↦ hG i (by omega)), ← hG k (Nat.lt_succ_self k), update_self]
  unfold lab3
  rw [key A n F (fun _ _ ↦ rfl), key B n F (fun _ _ ↦ rfl), key C m F (fun _ _ ↦ rfl)]

end Lab3

/-! ## The stage labels -/

section Stages3

variable (A B C : Nat → Nat) (n m : Nat) (X Y : Nat) (f : Nat → Bool)

/-- The forward sweep's labels. -/
def fwd3 (pa pb pc : Nat) : Nat → Bool :=
  lab3 A B C n m f (sA X Y pa) (sB X Y pb) (sC X Y pc)

end Stages3

section Cells3

variable {A B C : Nat → Nat} {n m : Nat} {X Y : Nat} (f : Nat → Bool)

/-- The simp set that pushes a cell's reads and writes into the registers. -/
macro "reg3_simp" hs:term : tactic => `(tactic| simp (disch := omega) only [lab3_a $hs,
  lab3_b $hs, lab3_c $hs, upd3_a $hs, upd3_b $hs, upd3_c $hs, update_eq, update_neq,
  update_idem])

/-! ### The forward sweep -/

/-- The first forward cell. -/
theorem first3 (hs : Sep3 A B C n m) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    cxA (C 0) (B 1) (cxA (C 0) (A 1) (ccxA (A 0) (B 0) (C 0) (fwd3 A B C n m X Y f 1 1 0))) =
      fwd3 A B C n m X Y f 2 2 1 := by
  unfold fwd3 cxA ccxA
  reg3_simp hs
  rw [first_carry, sA_step, sB_step, sC_step]

/-- An interior forward cell. -/
theorem int3 (hs : Sep3 A B C n m) {k : Nat} (hk : 1 ≤ k) (hkn : k + 1 < n) (hkm : k < m) :
    cxA (C k) (B (k + 1)) (cxA (C k) (A (k + 1)) (cxA (C (k - 1)) (C k)
      (ccxA (A k) (B k) (C k) (fwd3 A B C n m X Y f (k + 1) (k + 1) k)))) =
      fwd3 A B C n m X Y f (k + 1 + 1) (k + 1 + 1) (k + 1) := by
  unfold fwd3 cxA ccxA
  reg3_simp hs
  rw [fwd_carry hk (Nat.lt_succ_self k), sA_step, sB_step, sC_step]

/-- The last forward cell, at bit `k`: the carry out of bit `k`, not spread. -/
theorem last3 (hs : Sep3 A B C n m) {k : Nat} (hk : 1 ≤ k) (hkn : k < n) (hkm : k < m) :
    cxA (C (k - 1)) (C k) (ccxA (A k) (B k) (C k) (fwd3 A B C n m X Y f (k + 1) (k + 1) k)) =
      fwd3 A B C n m X Y f (k + 1) (k + 1) (k + 1) := by
  unfold fwd3 cxA ccxA
  reg3_simp hs
  rw [fwd_carry hk (Nat.lt_succ_self k), sC_step]

/-! ### The cascade -/

/-- A cascade cell. -/
theorem cas3 (hs : Sep3 A B C n m) {k : Nat} (hk : k < n) (a b c : Nat → Bool) :
    cxA (A k) (B k) (lab3 A B C n m f a (casB a b k) c) =
      lab3 A B C n m f a (casB a b (k + 1)) c := by
  unfold cxA
  reg3_simp hs
  rw [casB_step]

/-- The cascade's end: the target holds `X ⊕ Y`. -/
theorem casEnd3 (c : Nat → Bool) :
    lab3 A B C n m f (sA X Y n) (casB (sA X Y n) (sB X Y n) n) c =
      lab3 A B C n m f (sA X Y n) (uB X Y n) c := by
  refine lab3_congr (fun _ _ ↦ rfl) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  unfold casB
  rw [ite_eq_left hi, sA_lt hi, sB_lt hi, uB_lt hi]
  cases X.testBit i <;> cases Y.testBit i <;> cases carryAtB X Y i <;> rfl

/-! ### The adder's reverse sweep, for any carries above the cell -/

/-- Before an interior reverse release, at bit `i`: the sum bit `i + 1`, the addend restored, the
carry of bit `i` left as `κ (i + 1) ⊕ κ i`. -/
theorem revIntPre3 (hs : Sep3 A B C n m) {i : Nat} (hi : 1 ≤ i) (hin : i + 2 ≤ n) (him : i < m)
    (c : Nat → Bool) (hci : c i = carryAtB X Y (i + 1)) (hcp : c (i - 1) = carryAtB X Y i) :
    cxA (C (i - 1)) (C i) (cxA (C i) (A (i + 1)) (cxA (C i) (B (i + 1))
      (lab3 A B C n m f (sA X Y (i + 1 + 1)) (uB X Y (i + 1 + 1)) c))) =
      lab3 A B C n m f (sA X Y (i + 1)) (uB X Y (i + 1))
        (update c i (xor (carryAtB X Y (i + 1)) (carryAtB X Y i))) := by
  unfold cxA
  reg3_simp hs
  rw [hci, hcp, uB_unstep, sA_unstep]

/-- Before the first reverse release, at bit `0`. -/
theorem revFirstPre3 (hs : Sep3 A B C n m) (hn : 2 ≤ n) (hm : 1 ≤ m) (c : Nat → Bool)
    (hc0 : c 0 = carryAtB X Y 1) :
    cxA (C 0) (A 1) (cxA (C 0) (B 1) (lab3 A B C n m f (sA X Y (1 + 1)) (uB X Y (1 + 1)) c)) =
      lab3 A B C n m f (sA X Y 1) (uB X Y 1) c := by
  unfold cxA
  reg3_simp hs
  rw [hc0, uB_unstep, sA_unstep]

/-! ### The comparator's reverse sweep: the forward sweep undone -/

/-- Before the release of the top carry, at bit `j`: no spread to undo. -/
theorem cmpTopPre3 (hs : Sep3 A B C n m) {j : Nat} (hj : 1 ≤ j) (hjm : j < m) :
    cxA (C (j - 1)) (C j) (fwd3 A B C n m X Y f (j + 1) (j + 1) (j + 1)) =
      lab3 A B C n m f (sA X Y (j + 1)) (sB X Y (j + 1))
        (update (sC X Y (j + 1)) j (xor (carryAtB X Y (j + 1)) (carryAtB X Y j))) := by
  unfold fwd3 cxA
  reg3_simp hs
  rw [sC_lt (Nat.lt_succ_self j), sC_lt (by omega : j - 1 < j + 1), Nat.sub_add_cancel hj]

/-- Before an interior release, at bit `j`: the spread into bit `j + 1` undone. -/
theorem cmpIntPre3 (hs : Sep3 A B C n m) {j : Nat} (hj : 1 ≤ j) (hjn : j + 1 < n) (hjm : j < m) :
    cxA (C (j - 1)) (C j) (cxA (C j) (A (j + 1)) (cxA (C j) (B (j + 1))
      (fwd3 A B C n m X Y f (j + 1 + 1) (j + 1 + 1) (j + 1)))) =
      lab3 A B C n m f (sA X Y (j + 1)) (sB X Y (j + 1))
        (update (sC X Y (j + 1)) j (xor (carryAtB X Y (j + 1)) (carryAtB X Y j))) := by
  unfold fwd3 cxA
  reg3_simp hs
  rw [sC_lt (Nat.lt_succ_self j), sC_lt (by omega : j - 1 < j + 1), Nat.sub_add_cancel hj,
    sB_unstep, sA_unstep]

/-- Before the release of the first carry, at bit `0`. -/
theorem cmpFirstPre3 (hs : Sep3 A B C n m) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    cxA (C 0) (A 1) (cxA (C 0) (B 1) (fwd3 A B C n m X Y f (1 + 1) (1 + 1) 1)) =
      fwd3 A B C n m X Y f 1 1 1 := by
  unfold fwd3 cxA
  reg3_simp hs
  rw [sC_lt Nat.zero_lt_one, sB_unstep, sA_unstep]

end Cells3

#verify_clean wr_at
#verify_clean upd_wr_in
#verify_clean upd_wr_out
#verify_clean lab3_self
#verify_clean first3
#verify_clean int3
#verify_clean last3
#verify_clean cas3
#verify_clean casEnd3
#verify_clean revIntPre3
#verify_clean revFirstPre3
#verify_clean cmpTopPre3
#verify_clean cmpIntPre3
#verify_clean cmpFirstPre3

end FormalRV.Audit.Shared.MeasAdder
