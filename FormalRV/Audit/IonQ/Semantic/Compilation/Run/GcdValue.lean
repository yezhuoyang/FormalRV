import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdValue.Integers

/-!
# The recorded binary GCD computes the division and the multiplication

`GcdParts` gives the record and the two replays as changes of the word (`gcdRecordW`,
`gcdDivPart`, `gcdMulPart`), with no hypothesis on what the registers hold.  This module follows
them as integers: the record is a binary GCD on `u = 2^n − K`, `w = 2x + 2^n − K` that stores
its flags in the registers' top wires, the division replays its steps on the registers `(A, B)`
from `(0, y)`, the multiplication replays them backwards from `(y, y)`.

* `recStep`, `recUW`, `recA`, `recM`, `recFlag`: the record as integers, its flags and the five
  wires each group stores; `c6bits_five`: three valid pairs of flags compress to five wires.
* `RecLay`, `RecFits`, `RecInv`, `recInv_group`, `recInv_groups`, `RecStart`, `recInv_pre`,
  `RecDone`, **`gcdRecordW_done`**: on words, when the integer record fits the widths of its
  steps and ends at `(1, 1)`, the record leaves the stored flags of the integer record and clears
  the registers otherwise.
* `NoWrap`, `gsW_eq`, `RecNoWrap`, `recUW_odd`, `recStep_zmod`: a step that does not wrap takes
  `w` to `(w ∓ u)/2`, both registers stay odd, and modulo an odd modulus `2·w' = w ∓ u`.
* `divAB`, `DivExact`, `ABRel`, `divAB_zmod`, **`divAB_result`**: the division as integers; when
  each step is exact its registers are `c` times the record's, so they end at the value of `c`,
  `c·x = y`.
* `mulAB`, `MulExact`, `mulAB_zmod`, **`mulAB_result`**: the multiplication as integers; it ends
  at `(0, x·y)` modulo `2^n − K`.
* `abW`, `RplLay`, `divStepW_val`, `mulStepW_val`, `flags_fetch`, `divGroup_abW`,
  **`gcdDiv_abW`**, `mulGroup_abW`, **`gcdMul_abW`**: on words the replays only change the two
  registers, to the integer values.

The record's fit, its end at `(1, 1)`, the absence of a wrap and the replays' exactness are the
failure sets of the recorded GCD, which the paper's failure rate bounds.

`GcdValue.Integers` holds the first part of this development.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Core
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.Audit.Shared.WordContract (setRegN testBit_setRegN)

/-! ## The replays on words -/

/-- The word with the operand `A` on `[aB, aB + n)` and the accumulator `B` on
`[bB, bB + n + 1)`. -/
def abW (n aB bB A B : Nat) (g : Word) : Word := seg bB (n + 1) B.testBit (seg aB n A.testBit g)

theorem abW_abW {n aB bB A B A' B' : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) :
    abW n aB bB A' B' (abW n aB bB A B g) = abW n aB bB A' B' g := by
  unfold abW
  rw [seg_comm (b := aB) (n := n) (b' := bB) (n' := n + 1) d, seg_idem, seg_idem]

theorem abW_A {n aB bB A B : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) {i : Nat}
    (hi : i < n) : abW n aB bB A B g (aB + i) = A.testBit i := by
  unfold abW; rw [seg_out (by omega), seg_at hi]

theorem abW_B {n aB bB A B : Nat} (g : Word) {i : Nat} (hi : i < n + 1) :
    abW n aB bB A B g (bB + i) = B.testBit i := by
  unfold abW; rw [seg_at hi]

theorem abW_off {n aB bB A B : Nat} (g : Word) {v : Nat} (ha : v < aB ∨ aB + n ≤ v)
    (hb : v < bB ∨ bB + (n + 1) ≤ v) : abW n aB bB A B g v = g v := by
  unfold abW; rw [seg_out hb, seg_out ha]

/-- The accumulator after the swap of its low wires, as a value. -/
theorem cswapB_lt {n : Nat} (c : Bool) {A B : Nat} (hA : A < 2 ^ n) (hB : B < 2 ^ n) :
    cswapB n c A B = if c = true then A else B := by
  unfold cswapB
  rw [setRegN_low, Nat.div_eq_of_lt hB, Nat.mul_zero, Nat.add_zero]
  split_ifs
  · exact Nat.mod_eq_of_lt hA
  · exact Nat.mod_eq_of_lt hB

/-- **A step of the division on words**: from the operand `A` and the accumulator `B`, with
the flags `a`, `m`, the registers become the step's integer values. -/
theorem divStepW_val {n kap tau fix K aB bB zA zM A B : Nat} {g : Word} (hA : A < 2 ^ n)
    (hB : B < 2 ^ n)
    (hgA : ∀ i < n, g (aB + i) = A.testBit i) (hgB : ∀ i < n + 1, g (bB + i) = B.testBit i)
    (hD : divAddVal n kap K (g zA) A (fixLow n tau fix K (g zA) B) < 2 ^ n) :
    divStepW n kap tau fix K aB bB zA zM g =
      abW n aB bB
        (if g zM = true then divAddVal n kap K (g zA) A (fixLow n tau fix K (g zA) B) else A)
        (if g zM = true then A else divAddVal n kap K (g zA) A (fixLow n tau fix K (g zA) B))
        g := by
  have e1 : regVal aB n g = A := by rw [regVal_eq_mod hgA, Nat.mod_eq_of_lt hA]
  have e2 : regVal bB (n + 1) g = B := by
    rw [regVal_eq_mod hgB, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  unfold divStepW abStepW
  rw [e1, e2]
  beta_reduce
  rw [cswapB_lt _ hA hD]
  unfold abW cswapA
  rfl

/-- **A step of the multiplication on words**: from the operand `A` and the accumulator `B`,
with the flags `a`, `m`, the registers become the step's integer values. -/
theorem mulStepW_val {n kap tau fix K aB bB zA zM A B : Nat} {g : Word}
    (hA : A < 2 ^ n) (hB : B < 2 ^ n)
    (hgA : ∀ i < n, g (aB + i) = A.testBit i) (hgB : ∀ i < n + 1, g (bB + i) = B.testBit i) :
    mulStepW n kap tau fix K aB bB zA zM g =
      abW n aB bB (cswapA (g zM) A B)
        (mulStepVal n kap tau fix K (g zA) (cswapA (g zM) A B) (if g zM = true then A else B))
        g := by
  have e1 : regVal aB n g = A := by rw [regVal_eq_mod hgA, Nat.mod_eq_of_lt hA]
  have e2 : regVal bB (n + 1) g = B := by
    rw [regVal_eq_mod hgB, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  unfold mulStepW abStepW
  rw [e1, e2]
  beta_reduce
  rw [cswapB_lt _ hA hB]
  rfl

/-- The operand and the accumulator apart from each other, from the two registers of the
record and from its six flag wires. -/
structure RplLay (n M uB wB zB aB bB : Nat) : Prop where
  ab : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB
  au : aB + n ≤ uB ∨ uB + M ≤ aB
  aw : aB + n ≤ wB ∨ wB + M ≤ aB
  az : aB + n ≤ zB ∨ zB + 6 ≤ aB
  bu : bB + (n + 1) ≤ uB ∨ uB + M ≤ bB
  bw : bB + (n + 1) ≤ wB ∨ wB + M ≤ bB
  bz : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB

theorem divAB_succ {n kap tau nFix K : Nat} {fa fm : Nat → Bool} {y k : Nat} (hk : 1 ≤ k) :
    divAB n kap tau nFix K fa fm y (k + 1) =
      if fm k = true then
        (divAddVal n kap K (fa k) (divAB n kap tau nFix K fa fm y k).1
          (fixLow n tau (nFix + 1 - k) K (fa k) (divAB n kap tau nFix K fa fm y k).2),
          (divAB n kap tau nFix K fa fm y k).1)
      else ((divAB n kap tau nFix K fa fm y k).1,
        divAddVal n kap K (fa k) (divAB n kap tau nFix K fa fm y k).1
          (fixLow n tau (nFix + 1 - k) K (fa k) (divAB n kap tau nFix K fa fm y k).2)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rfl

/-- **A step of the division on a word holding its registers**, with its flags on the wires:
the registers become the next ones. -/
theorem divStep_abW {n kap tau nFix K aB bB zA zM y k : Nat} {fa fm : Nat → Bool} {g : Word}
    (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) (hk : 1 ≤ k)
    (hb0 : (divAB n kap tau nFix K fa fm y k).1 < 2 ^ n)
    (hb1 : (divAB n kap tau nFix K fa fm y k).2 < 2 ^ n)
    (hb2 : (divAB n kap tau nFix K fa fm y (k + 1)).1 < 2 ^ n)
    (hb3 : (divAB n kap tau nFix K fa fm y (k + 1)).2 < 2 ^ n)
    (ha : g zA = fa k) (hm : g zM = fm k)
    (hza : zA < aB ∨ aB + n ≤ zA) (hzb : zA < bB ∨ bB + (n + 1) ≤ zA)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM) :
    divStepW n kap tau (nFix + 1 - k) K aB bB zA zM
        (abW n aB bB (divAB n kap tau nFix K fa fm y k).1 (divAB n kap tau nFix K fa fm y k).2 g) =
      abW n aB bB (divAB n kap tau nFix K fa fm y (k + 1)).1
        (divAB n kap tau nFix K fa fm y (k + 1)).2 g := by
  have hD : divAddVal n kap K (fa k) (divAB n kap tau nFix K fa fm y k).1
      (fixLow n tau (nFix + 1 - k) K (fa k) (divAB n kap tau nFix K fa fm y k).2) < 2 ^ n := by
    rw [divAB_succ hk] at hb2 hb3
    split_ifs at hb2 hb3
    · exact hb2
    · exact hb3
  rw [divStepW_val hb0 hb1 (fun i hi ↦ abW_A g d hi) (fun i hi ↦ abW_B g hi)
    (by rw [abW_off g hza hzb, ha]; exact hD), abW_off g hza hzb, abW_off g hma hmb, ha, hm,
    abW_abW g d, divAB_succ hk]
  split_ifs <;> rfl

/-! ## The flags' gadgets leave the operand and the accumulator -/

theorem pairS_abW {n aB bB A B : Nat} {P Q : Nat → Nat} (g : Word) (k : Nat)
    (hP : ∀ i < k, (P i < aB ∨ aB + n ≤ P i) ∧ (P i < bB ∨ bB + (n + 1) ≤ P i))
    (hQ : ∀ i < k, (Q i < aB ∨ aB + n ≤ Q i) ∧ (Q i < bB ∨ bB + (n + 1) ≤ Q i)) :
    pairS P Q (abW n aB bB A B g) k = abW n aB bB A B (pairS P Q g k) := by
  funext u
  by_cases hu : (u < aB ∨ aB + n ≤ u) ∧ (u < bB ∨ bB + (n + 1) ≤ u)
  · rw [abW_off _ hu.1 hu.2]
    exact pairS_agree P Q k (fun i hi ↦ ⟨abW_off g (hP i hi).1 (hP i hi).2,
      abW_off g (hQ i hi).1 (hQ i hi).2⟩) (abW_off g hu.1 hu.2)
  · have hne : ∀ i < k, u ≠ P i ∧ u ≠ Q i := fun i hi ↦
      ⟨fun e ↦ hu (e ▸ hP i hi), fun e ↦ hu (e ▸ hQ i hi)⟩
    rw [pairS_off P Q _ k hne]
    unfold abW
    simp only [seg]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem seg6_abW {n aB bB A B zB : Nat} (f : Nat → Bool) (g : Word)
    (hza : aB + n ≤ zB ∨ zB + 6 ≤ aB) (hzb : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB) :
    seg zB 6 f (abW n aB bB A B g) = abW n aB bB A B (seg zB 6 f g) := by
  unfold abW
  rw [seg_comm (b := zB) (n := 6) (b' := bB) (n' := n + 1) (by omega),
    seg_comm (b := zB) (n := 6) (b' := aB) (n' := n) (by omega)]

theorem c6W_abW {n aB bB A B zB : Nat} (g : Word)
    (hza : aB + n ≤ zB ∨ zB + 6 ≤ aB) (hzb : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB) :
    c6W zB (abW n aB bB A B g) = abW n aB bB A B (c6W zB g) := by
  unfold c6W
  rw [abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega), seg6_abW _ g hza hzb]

theorem d6W_abW {n aB bB A B zB : Nat} (g : Word)
    (hza : aB + n ≤ zB ∨ zB + 6 ≤ aB) (hzb : bB + (n + 1) ≤ zB ∨ zB + 6 ≤ bB) :
    d6W zB (abW n aB bB A B g) = abW n aB bB A B (d6W zB g) := by
  unfold d6W
  rw [abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega),
    abW_off g (by omega) (by omega), abW_off g (by omega) (by omega), seg6_abW _ g hza hzb]

/-- A stored flag's wire is in one of the two registers. -/
theorem flagWire_mem' {M j uB wB i : Nat} (h : (5 * j + i) / 2 < M) :
    ∃ q < M, flagWire M j uB wB i = uB + q ∨ flagWire M j uB wB i = wB + q := by
  rcases flagWire_cases (uB := uB) (wB := wB) h with ⟨e, _⟩ | ⟨e, _⟩
  · exact ⟨_, by omega, Or.inr e⟩
  · exact ⟨_, by omega, Or.inl e⟩

theorem fetchW_abW {n aB bB A B M j uB wB zB : Nat} (R : RplLay n M uB wB zB aB bB)
    (hM : ∀ i < 5, (5 * j + i) / 2 < M) (g : Word) :
    fetchW M j uB wB zB (abW n aB bB A B g) = abW n aB bB A B (fetchW M j uB wB zB g) := by
  have := R.au; have := R.aw; have := R.az; have := R.bu; have := R.bw; have := R.bz
  unfold fetchW
  refine pairS_abW g 5 (fun i hi ↦ ?_) (fun i hi ↦ ⟨by omega, by omega⟩)
  obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;> rw [e] <;> omega

theorem storeW_abW {n aB bB A B M j uB wB zB : Nat} (R : RplLay n M uB wB zB aB bB)
    (hM : ∀ i < 5, (5 * j + i) / 2 < M) (g : Word) :
    storeW M j uB wB zB (abW n aB bB A B g) = abW n aB bB A B (storeW M j uB wB zB g) := by
  have := R.au; have := R.aw; have := R.az; have := R.bu; have := R.bw; have := R.bz
  unfold storeW
  refine pairS_abW g 5 (fun i hi ↦ ⟨by omega, by omega⟩) (fun i hi ↦ ?_)
  obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;> rw [e] <;> omega

/-- The six flags of group `j` decompressed. -/
def recBits (n pad tr u0 w0 j : Nat) : Nat → Bool :=
  bits6 (recA n pad tr u0 w0 (3 * j)) (recM n pad tr u0 w0 (3 * j))
    (recA n pad tr u0 w0 (3 * j + 1)) (recM n pad tr u0 w0 (3 * j + 1))
    (recA n pad tr u0 w0 (3 * j + 2)) (recM n pad tr u0 w0 (3 * j + 2))

/-- **A group's flags fetched and decompressed**: the six flag wires hold the group's flags and
its stored wires are clear; compressing and storing them again gives the word back. -/
theorem flags_fetch {n pad tr M nG uB wB zB u0 w0 j : Nat} (L : RecLay n pad M nG uB wB zB)
    (hj : j < nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i) :
    d6W zB (fetchW M j uB wB zB g) =
      seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) ∧
    (∀ i < 5, fetchW M j uB wB zB g (flagWire M j uB wB i) = false) ∧
    storeW M j uB wB zB (c6W zB (seg zB 6 (recBits n pad tr u0 w0 j)
      (fetchW M j uB wB zB g))) = g := by
  have uw := L.uw; have uz := L.uz; have wz := L.wz
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have hPQ6 : ∀ i < 5, ∀ i' < 6, flagWire M j uB wB i ≠ zB + i' := by
    intro i hi i' hi' e
    obtain ⟨q, hq, e' | e'⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;> rw [e'] at e <;>
      omega
  have hPQ : ∀ i < 5, ∀ i' < 5, flagWire M j uB wB i ≠ zB + i' :=
    fun i hi i' hi' ↦ hPQ6 i hi i' (by omega)
  have hPP : ∀ i < 5, ∀ i' < 5, flagWire M j uB wB i = flagWire M j uB wB i' → i = i' :=
    fun i hi i' hi' e ↦ by have := flagWire_inj2 uw (hM i hi) (hM i' hi') e; omega
  have hQQ : ∀ i < 5, ∀ i' < 5, zB + i = zB + i' → i = i' := fun _ _ _ _ e ↦ by omega
  have F1z : ∀ i < 5, fetchW M j uB wB zB g (zB + i) = recFlag n pad tr u0 w0 j i := by
    intro i hi
    unfold fetchW
    rw [pairS_Q hPQ hQQ hPP i hi, hz i (by omega), hf i hi, Bool.false_xor]
  have F1f : ∀ i < 5, fetchW M j uB wB zB g (flagWire M j uB wB i) = false := by
    intro i hi
    unfold fetchW
    rw [pairS_P hPQ hPP i hi, hz i (by omega)]
  have F1o : ∀ v, (∀ i < 5, v ≠ flagWire M j uB wB i ∧ v ≠ zB + i) →
      fetchW M j uB wB zB g v = g v := fun v h ↦ pairS_off _ _ _ 5 h
  have F15 : fetchW M j uB wB zB g (zB + 5) = false := by
    rw [F1o _ (fun i hi ↦ ⟨fun e ↦ hPQ6 i hi 5 (by omega) e.symm, by omega⟩), hz 5 (by omega)]
  have hv : c6bits (recA n pad tr u0 w0 (3 * j)) (recM n pad tr u0 w0 (3 * j))
      (recA n pad tr u0 w0 (3 * j + 1)) (recM n pad tr u0 w0 (3 * j + 1))
      (recA n pad tr u0 w0 (3 * j + 2)) (recM n pad tr u0 w0 (3 * j + 2)) 5 = false :=
    c6bits_five _ _ _ _ _ _ gsM_imp gsM_imp gsM_imp
  refine ⟨?_, F1f, ?_⟩
  · have F10 : fetchW M j uB wB zB g zB = recFlag n pad tr u0 w0 j 0 := by
      have := F1z 0 (by omega); rwa [Nat.add_zero] at this
    unfold d6W
    rw [F10, F1z 1 (by omega), F1z 2 (by omega), F1z 3 (by omega), F1z 4 (by omega), F15]
    unfold recFlag recBits
    rw [← hv, d6_c6]
  · have hc : c6W zB (seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g)) =
        seg zB 6 (recFlag n pad tr u0 w0 j) (fetchW M j uB wB zB g) := by
      have s0 : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) zB =
          recBits n pad tr u0 w0 j 0 := by
        have := seg_at (b := zB) (n := 6) (a := recBits n pad tr u0 w0 j)
          (f := fetchW M j uB wB zB g) (i := 0) (by omega)
        rwa [Nat.add_zero] at this
      unfold c6W
      rw [s0, seg_at (by omega), seg_at (by omega), seg_at (by omega), seg_at (by omega),
        seg_at (by omega), seg_idem]
      rfl
    rw [hc]
    unfold storeW
    funext v
    by_cases hv1 : ∃ i < 5, v = flagWire M j uB wB i
    · obtain ⟨i, hi, rfl⟩ := hv1
      rw [pairS_Q (fun a ha b hb e ↦ hPQ b hb a ha e.symm) hPP hQQ i hi,
        seg_out (by obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;>
          rw [e] <;> omega), seg_at (n := 6) (by omega), F1f i hi, Bool.false_xor, hf i hi]
    · by_cases hv2 : ∃ i < 5, v = zB + i
      · obtain ⟨i, hi, rfl⟩ := hv2
        rw [pairS_P (fun a ha b hb e ↦ hPQ b hb a ha e.symm) hQQ i hi,
          seg_out (by obtain ⟨q, hq, e | e⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i hi) <;>
            rw [e] <;> omega), F1f i hi, hz i (by omega)]
      · have hne : ∀ i < 5, v ≠ zB + i ∧ v ≠ flagWire M j uB wB i :=
          fun i hi ↦ ⟨fun e ↦ hv2 ⟨i, hi, e⟩, fun e ↦ hv1 ⟨i, hi, e⟩⟩
        rw [pairS_off _ _ _ 5 hne]
        by_cases h5 : v = zB + 5
        · subst h5
          rw [seg_at (by omega), hz 5 (by omega)]
          unfold recFlag
          exact hv
        · by_cases hz6 : zB ≤ v ∧ v < zB + 6
          · exact absurd ⟨v - zB, by omega, by omega⟩ hv2
          · rw [seg_out (by omega), F1o v (fun i hi ↦ ⟨(hne i hi).2, (hne i hi).1⟩)]

/-- The six flag wires after a group's flags are decompressed. -/
theorem recBits_seg {n pad tr u0 w0 j zB : Nat} (f : Word) {t : Nat} (ht : t < 3) :
    seg zB 6 (recBits n pad tr u0 w0 j) f (zB + 2 * t) = recA n pad tr u0 w0 (3 * j + t) ∧
      seg zB 6 (recBits n pad tr u0 w0 j) f (zB + 2 * t + 1) = recM n pad tr u0 w0 (3 * j + t) := by
  rw [seg_at (by omega), show zB + 2 * t + 1 = zB + (2 * t + 1) by omega, seg_at (by omega)]
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **A group of the division after the first, on words**: on a word whose flag wires are clear
and whose stored wires hold the record's group `j`, it takes the registers from the division's
before step `3j` to its before step `3j + 3`, and leaves the rest. -/
theorem divGroup_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y j : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hj : j < nG) (hj1 : 1 ≤ j) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ k, 3 * j ≤ k → k ≤ 3 * j + 3 →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n) :
    (divGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).X
        (abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j)).1 (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j)).2 g) =
      abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j + 3)).1 (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j + 3)).2 g := by
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hj hz hf
  show storeW M j uB wB zB (c6W zB (divStepW n kap tau (nFix + 1 - (3 * j + 2)) K aB bB (zB + 4)
    (zB + 5) (divStepW n kap tau (nFix + 1 - (3 * j + 1)) K aB bB (zB + 2) (zB + 3)
    (divStepW n kap tau (nFix + 1 - 3 * j) K aB bB zB (zB + 1)
    (d6W zB (fetchW M j uB wB zB (abW n aB bB _ _ g))))))) = _
  rw [fetchW_abW R hM, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at z0 z1 z2
  rw [divStep_abW ab (by omega) (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 z0.1 z0.2
      (by omega) (by omega) (by omega) (by omega),
    divStep_abW ab (by omega) (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 z1.1 z1.2
      (by omega) (by omega) (by omega) (by omega),
    divStep_abW ab (by omega) (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (by rw [show zB + 4 = zB + 2 * 2 by omega]; exact z2.1)
      (by rw [show zB + 5 = zB + 2 * 2 + 1 by omega]; exact z2.2)
      (by omega) (by omega) (by omega) (by omega),
    c6W_abW _ az bz, storeW_abW R hM, hst]

/-- The swap of the operand and the accumulator's low wires on a word holding them. -/
theorem cswapMW_abW {n zM aB bB A B : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB)
    (hza : zM < aB ∨ aB + n ≤ zM) (hzb : zM < bB ∨ bB + (n + 1) ≤ zM) (hA : A < 2 ^ n)
    (hB : B < 2 ^ n) :
    cswapMW n zM aB bB (abW n aB bB A B g) =
      abW n aB bB (if g zM = true then B else A) (if g zM = true then A else B) g := by
  unfold cswapMW
  rw [cswapW_low _ _ A B (fun i hi ↦ abW_A g d hi) (fun i hi ↦ abW_B g hi) (by unfold Disj; omega),
    abW_off g hza hzb, cswapB_lt _ hA hB]
  show abW n aB bB _ _ (abW n aB bB A B g) = _
  rw [abW_abW g d]
  unfold cswapA
  rfl

/-- The operand XORed by the accumulator when the two hold the same number. -/
theorem cxRegW_abW {n aB bB A : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) :
    cxRegW bB aB n (abW n aB bB A A g) = abW n aB bB 0 A g := by
  unfold cxRegW
  rw [seg_congr (a' := fun _ ↦ false) (fun k hk ↦ by
    rw [abW_A g d hk, show bB + k = bB + k from rfl, abW_B g (by omega), Bool.xor_self])]
  unfold abW
  rw [← seg_comm (b := bB) (n := n + 1) (b' := aB) (n' := n) (by omega), seg_idem]
  congr 1
  exact seg_congr fun k _ ↦ by simp

/-- The division's groups after the first, on words. -/
theorem divIter_X {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ k, 1 ≤ k → k ≤ 3 * nG →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n) :
    ∀ m, m + 1 ≤ nG →
      (Part.iter (fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k)) m).X
        (abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 3).1
          (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 3).2 g) =
      abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * m + 3)).1
        (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * m + 3)).2 g := by
  intro m
  induction m with
  | zero => intro _; rw [Part.iter_X_zero]
  | succ m ih =>
    intro hm
    rw [Part.iter_X_succ, ih (by omega)]
    have e := divGroup_abW (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
      (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R (j := 1 + m)
      (by omega) (by omega) hz (hf (1 + m) (by omega))
      (fun k h1 h2 ↦ hb k (by omega) (by omega))
    rw [show 3 * (1 + m) = 3 * m + 3 by ring, show 3 * m + 3 + 3 = 3 * (m + 1) + 3 by ring] at e
    exact e

/-- **The division on words**: on a word holding `0` and `y` in the operand and the accumulator,
whose flag wires are clear and whose stored wires hold the record's flags, `iqGcdDiv` leaves the
accumulator at the division's last register and clears the operand, when the division's two
last registers agree. -/
theorem gcdDiv_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hnG : 1 ≤ nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hy : y < 2 ^ n)
    (hb : ∀ k, 1 ≤ k → k ≤ 3 * nG →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n)
    (hfin : (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)).1 =
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)).2) :
    (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).X (abW n aB bB 0 y g) =
      abW n aB bB 0
        (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)).2 g := by
  have hM0 : ∀ i < 5, (5 * 0 + i) / 2 < M := fun i hi ↦ by have := L.fl 0 hnG; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hnG hz (hf 0 hnG)
  -- the groups after the first
  have hiter := divIter_X (del := del) tape L R hz hf hb
  have hgX : ∀ R, (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).X R =
      cxRegW bB aB n ((Part.iter (fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB
        (1 + k)) (nG - 1)).X (storeW M 0 uB wB zB (c6W zB (divStepW n kap tau (nFix - 1) K aB bB
          (zB + 4) (zB + 5) (divStepW n kap tau nFix K aB bB (zB + 2) (zB + 3)
            (cswapMW n (zB + 1) aB bB (d6W zB (fetchW M 0 uB wB zB R)))))))) := fun R ↦ rfl
  rw [hgX, fetchW_abW R hM0, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 0) (fetchW M 0 uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at z0 z1 z2
  rw [cswapMW_abW G ab (by omega) (by omega) (by omega) hy, z0.2]
  have d1 : (if recM n pad tr u0 w0 0 = true then y else 0) =
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 1).1 ∧
      (if recM n pad tr u0 w0 0 = true then 0 else y) =
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 1).2 := by
    simp only [divAB]
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [d1.1, d1.2]
  have e1 := divStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (k := 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab (by omega) (hb 1 (by omega) (by omega)).1
    (hb 1 (by omega) (by omega)).2 (hb 2 (by omega) (by omega)).1 (hb 2 (by omega) (by omega)).2
    z1.1 (by rw [show zB + 3 = zB + 2 + 1 by omega]; exact z1.2)
    (by omega) (by omega) (by omega) (by omega)
  have e2 := divStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (k := 2) (g := G) (zA := zB + 4) (zM := zB + 5) ab (by omega) (hb 2 (by omega) (by omega)).1
    (hb 2 (by omega) (by omega)).2 (hb 3 (by omega) (by omega)).1 (hb 3 (by omega) (by omega)).2
    (by rw [show zB + 4 = zB + 2 * 2 by omega]; exact z2.1)
    (by rw [show zB + 5 = zB + 2 * 2 + 1 by omega]; exact z2.2)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.reduceAdd, Nat.add_sub_cancel] at e1 e2
  rw [show nFix + 1 - 2 = nFix - 1 by omega] at e2
  rw [e1, e2, c6W_abW _ az bz, storeW_abW R hM0, hst, hiter (nG - 1) (by omega),
    show 3 * (nG - 1) + 3 = 3 * nG by omega, hfin, cxRegW_abW g ab]

/-- **A step of the multiplication on a word holding its registers**, with the flags of the
record's step `nS − 1 − d` on the wires: the registers become the next ones. -/
theorem mulStep_abW {n kap tau nFix K aB bB zA zM y nS d : Nat} {fa fm : Nat → Bool} {g : Word}
    (d' : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB)
    (hb0 : (mulAB n kap tau nFix K fa fm y nS d).1 < 2 ^ n)
    (hb1 : (mulAB n kap tau nFix K fa fm y nS d).2 < 2 ^ n)
    (ha : g zA = fa (nS - 1 - d)) (hm : g zM = fm (nS - 1 - d))
    (hza : zA < aB ∨ aB + n ≤ zA) (hzb : zA < bB ∨ bB + (n + 1) ≤ zA)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM) :
    mulStepW n kap tau (nFix + 1 - (nS - 1 - d)) K aB bB zA zM
        (abW n aB bB (mulAB n kap tau nFix K fa fm y nS d).1
          (mulAB n kap tau nFix K fa fm y nS d).2 g) =
      abW n aB bB (mulAB n kap tau nFix K fa fm y nS (d + 1)).1
        (mulAB n kap tau nFix K fa fm y nS (d + 1)).2 g := by
  rw [mulStepW_val hb0 hb1 (fun i hi ↦ abW_A g d' hi) (fun i hi ↦ abW_B g hi),
    abW_off g hza hzb, abW_off g hma hmb, ha, hm, abW_abW g d']
  rfl

/-- The operand XORed by the accumulator from a clear operand. -/
theorem cxRegW_abW0 {n aB bB B : Nat} (g : Word) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) :
    cxRegW bB aB n (abW n aB bB 0 B g) = abW n aB bB B B g := by
  unfold cxRegW
  rw [seg_congr (a' := B.testBit) (fun k hk ↦ by
    rw [abW_A g d hk, show bB + k = bB + k from rfl, abW_B g (by omega)]; simp)]
  unfold abW
  rw [← seg_comm (b := bB) (n := n + 1) (b' := aB) (n' := n) (by omega), seg_idem]

/-- **A group of the multiplication between the last and the first, on words**: it takes the
registers from after `3(nG − 1 − j)` undone steps to after three more, and leaves the rest. -/
theorem mulGroup_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y j : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hj : j < nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, 3 * (nG - 1 - j) ≤ d → d ≤ 3 * (nG - 1 - j) + 3 →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n) :
    (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).X
        (abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * (nG - 1 - j))).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0)
          y (3 * nG) (3 * (nG - 1 - j))).2 g) =
      abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * (nG - 1 - j) + 3)).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0)
          (recM n pad tr u0 w0) y (3 * nG) (3 * (nG - 1 - j) + 3)).2 g := by
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hj hz hf
  show storeW M j uB wB zB (c6W zB (mulStepW n kap tau (nFix + 1 - (3 * j + 2 - 2)) K aB bB
    (zB + 4 - 2 * 2) (zB + 5 - 2 * 2) (mulStepW n kap tau (nFix + 1 - (3 * j + 2 - 1)) K aB bB
    (zB + 4 - 2 * 1) (zB + 5 - 2 * 1) (mulStepW n kap tau (nFix + 1 - (3 * j + 2 - 0)) K aB bB
    (zB + 4 - 2 * 0) (zB + 5 - 2 * 0)
    (d6W zB (fetchW M j uB wB zB (abW n aB bB _ _ g))))))) = _
  rw [fetchW_abW R hM, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at z0 z1 z2
  have k0 : 3 * j + 2 = 3 * nG - 1 - 3 * (nG - 1 - j) := by omega
  have k1 : 3 * j + 1 = 3 * nG - 1 - (3 * (nG - 1 - j) + 1) := by omega
  have k2 : 3 * j = 3 * nG - 1 - (3 * (nG - 1 - j) + 2) := by omega
  have e0 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j)) (g := G) (zA := zB + 4) (zM := zB + 5) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
    (by rw [← k0, show zB + 4 = zB + 2 * 2 by omega]; exact z2.1)
    (by rw [← k0, show zB + 5 = zB + 2 * 2 + 1 by omega]; exact z2.2)
    (by omega) (by omega) (by omega) (by omega)
  have e1 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j) + 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
    (by rw [← k1]; exact z1.1)
    (by rw [← k1, show zB + 3 = zB + 2 + 1 by omega]; exact z1.2)
    (by omega) (by omega) (by omega) (by omega)
  have e2 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j) + 2) (g := G) (zA := zB) (zM := zB + 1) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
    (by rw [← k2]; exact z0.1) (by rw [← k2]; exact z0.2)
    (by omega) (by omega) (by omega) (by omega)
  rw [← k0] at e0
  rw [← k1] at e1
  rw [← k2] at e2
  rw [show zB + 4 - 2 * 2 = zB by omega, show zB + 5 - 2 * 2 = zB + 1 by omega,
    show zB + 4 - 2 * 1 = zB + 2 by omega, show zB + 5 - 2 * 1 = zB + 3 by omega,
    show zB + 4 - 2 * 0 = zB + 4 by omega, show zB + 5 - 2 * 0 = zB + 5 by omega,
    show 3 * j + 2 - 2 = 3 * j by omega, show 3 * j + 2 - 1 = 3 * j + 1 by omega,
    show 3 * j + 2 - 0 = 3 * j + 2 by omega, e0, e1, e2, c6W_abW _ az bz, storeW_abW R hM, hst]

/-- The multiplication's groups between the last and the first, on words. -/
theorem mulIter_X {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, d + 1 ≤ 3 * nG →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n) :
    ∀ m, m + 2 ≤ nG →
      (Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
        (nG - 1 - (1 + k))) m).X
        (abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * nG) 3).1
          (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) 3).2 g) =
      abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * m + 3)).1
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * m + 3)).2 g := by
  intro m
  induction m with
  | zero => intro _; rw [Part.iter_X_zero]
  | succ m ih =>
    intro hm
    rw [Part.iter_X_succ, ih (by omega)]
    have e := mulGroup_abW (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
      (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R
      (j := nG - 1 - (1 + m)) (by omega) hz (hf _ (by omega))
      (fun d h1 h2 ↦ hb d (by omega))
    rw [show 3 * (nG - 1 - (nG - 1 - (1 + m))) = 3 * m + 3 by omega,
      show 3 * m + 3 + 3 = 3 * (m + 1) + 3 by ring] at e
    exact e

/-- **The multiplication on words**: on a word holding `0` and `y` in the operand and the
accumulator, whose flag wires are clear and whose stored wires hold the record's flags,
`iqGcdMul` leaves the registers after the multiplication's last step and its swap under the
record's first second flag. -/
theorem gcdMul_abW {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hnG : 2 ≤ nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, d + 1 ≤ 3 * nG →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n) :
    (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).X (abW n aB bB 0 y g) =
      abW n aB bB
        (if recM n pad tr u0 w0 0 = true then
          (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).2
        else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).1)
        (if recM n pad tr u0 w0 0 = true then
          (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).1
        else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
            (3 * nG - 1)).2) g := by
  have hM0 : ∀ i < 5, (5 * 0 + i) / 2 < M := fun i hi ↦ by have := L.fl 0 (by omega); omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  -- the last group, by the group lemma
  have hlast : ∀ G, storeW M (nG - 1) uB wB zB (c6W zB
      (mulStepW n kap tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)
        (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
          (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5)
            (d6W zB (fetchW M (nG - 1) uB wB zB G)))))) =
      (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB (nG - 1)).X G := by
    intro G
    show _ = storeW M (nG - 1) uB wB zB (c6W zB (mulStepW n kap tau
      (nFix + 1 - (3 * (nG - 1) + 2 - 2)) K aB bB (zB + 4 - 2 * 2) (zB + 5 - 2 * 2)
      (mulStepW n kap tau (nFix + 1 - (3 * (nG - 1) + 2 - 1)) K aB bB (zB + 4 - 2 * 1)
      (zB + 5 - 2 * 1) (mulStepW n kap tau (nFix + 1 - (3 * (nG - 1) + 2 - 0)) K aB bB
      (zB + 4 - 2 * 0) (zB + 5 - 2 * 0) (d6W zB (fetchW M (nG - 1) uB wB zB G))))))
    rw [show zB + 4 - 2 * 2 = zB by omega, show zB + 5 - 2 * 2 = zB + 1 by omega,
      show zB + 4 - 2 * 1 = zB + 2 by omega, show zB + 5 - 2 * 1 = zB + 3 by omega,
      show zB + 4 - 2 * 0 = zB + 4 by omega, show zB + 5 - 2 * 0 = zB + 5 by omega,
      show 3 * (nG - 1) + 2 - 2 = 3 * nG - 3 by omega,
      show 3 * (nG - 1) + 2 - 1 = 3 * nG - 2 by omega,
      show 3 * (nG - 1) + 2 - 0 = 3 * nG - 1 by omega]
  -- the groups between
  have hiter := mulIter_X (del := del) tape L R hz hf hb
  have hgX : ∀ G, (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).X G =
      storeW M 0 uB wB zB (c6W zB (cswapMW n (zB + 1) aB bB
        (mulStepW n kap tau nFix K aB bB (zB + 2) (zB + 3)
          (mulStepW n kap tau (nFix - 1) K aB bB (zB + 4) (zB + 5)
            (d6W zB (fetchW M 0 uB wB zB
              ((Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
                (nG - 1 - (1 + k))) (nG - 2)).X
                (storeW M (nG - 1) uB wB zB (c6W zB
                  (mulStepW n kap tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)
                    (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
                      (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5)
                        (d6W zB (fetchW M (nG - 1) uB wB zB (cxRegW bB aB n G))))))))))))))) :=
    fun G ↦ rfl
  rw [hgX, hlast, cxRegW_abW0 g ab]
  have e0 := mulGroup_abW (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
    (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R (j := nG - 1) (by omega)
    hz (hf _ (by omega)) (fun d h1 h2 ↦ hb d (by omega))
  rw [show 3 * (nG - 1 - (nG - 1)) = 0 by omega, Nat.zero_add] at e0
  rw [show abW n aB bB y y g = abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0)
      (recM n pad tr u0 w0) y (3 * nG) 0).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0)
      (recM n pad tr u0 w0) y (3 * nG) 0).2 g from rfl, e0, hiter (nG - 2) (by omega),
    show 3 * (nG - 2) + 3 = 3 * nG - 3 by omega]
  -- the first group
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L (show 0 < nG by omega)
    hz (hf 0 (by omega))
  rw [fetchW_abW R hM0, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 0) (fetchW M 0 uB wB zB g) = G at hst
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
    (zB := zB) (fetchW M 0 uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at z0 z1 z2
  have e1 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * nG - 3) (g := G) (zA := zB + 4) (zM := zB + 5) ab
    (hb _ (by omega)).1 (hb _ (by omega)).2
    (by rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show zB + 4 = zB + 2 * 2 by omega];
        exact z2.1)
    (by rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show zB + 5 = zB + 2 * 2 + 1 by omega];
        exact z2.2)
    (by omega) (by omega) (by omega) (by omega)
  have e2 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * nG - 3 + 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab
    (hb _ (by omega)).1 (hb _ (by omega)).2
    (by rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega]; exact z1.1)
    (by rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega, show zB + 3 = zB + 2 + 1 by omega];
        exact z1.2)
    (by omega) (by omega) (by omega) (by omega)
  rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show nFix + 1 - 2 = nFix - 1 by omega] at e1
  rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega, Nat.add_sub_cancel,
    show 3 * nG - 3 + 1 + 1 = 3 * nG - 1 by omega] at e2
  rw [e1, e2, cswapMW_abW G ab (by omega) (by omega) (hb _ (by omega)).1 (hb _ (by omega)).2,
    z0.2, c6W_abW _ az bz, storeW_abW R hM0, hst]

/-! ## The replays' results -/

/-- A reduced number is the value of its residue. -/
theorem val_of_lt {N a : Nat} [NeZero N] (h : a < N) : (a : ZMod N).val = a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- **The division's result**: when the record from `(u₀, w₀)`, `u₀ ≡ 0`, `w₀ ≡ 2x`, fits,
does not wrap and ends at `(1, 1)` and every step of the division is exact, its last registers
are both the value of `c`, `c·x = y`. -/
theorem divAB_result {n kap tau nFix K pad tr u0 w0 x y nS : Nat} {c : ZMod (2 ^ n - K)}
    (hn : 1 ≤ n) (hk : kap ≤ n) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hnS : 1 ≤ nS)
    (hu0 : u0 % 2 = 1) (hw0 : w0 % 2 = 1) (hu0z : (u0 : ZMod (2 ^ n - K)) = 0)
    (hw0z : (w0 : ZMod (2 ^ n - K)) = 2 * x) (hy : y < 2 ^ n - K) (hc : c * x = y)
    (hfit : ∀ k ≤ nS, RecFits n pad tr u0 w0 k) (hnw : RecNoWrap n pad tr u0 w0 nS)
    (hend : recUW n pad tr u0 w0 nS = (1, 1))
    (h : DivExact n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS) :
    (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS).1 = c.val ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS).2 = c.val := by
  have hp : 0 < 2 ^ n - K := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  have : NeZero (2 ^ n - K) := ⟨by omega⟩
  obtain ⟨e1, e2, l1, l2⟩ := divAB_zmod hn hk hKo hK hu0 hw0 hu0z hw0z hy hc hfit hnw h nS hnS
    (le_refl _)
  rw [hend] at e1 e2
  simp only [Nat.cast_one, mul_one] at e1 e2
  exact ⟨by rw [← e1, val_of_lt l1], by rw [← e2, val_of_lt l2]⟩

/-- **The multiplication's result**: when the record fits, does not wrap and ends at `(1, 1)`
and every step of the multiplication is exact, after its last step and its swap under the
record's first second flag the operand is clear and the accumulator holds `x·y` modulo
`2^n − K`. -/
theorem mulAB_result {n kap tau nFix K pad tr u0 w0 x y nS : Nat} (hn : 1 ≤ n) (hk : kap ≤ n)
    (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hnS : 1 ≤ nS) (hu0 : u0 % 2 = 1) (hw0 : w0 % 2 = 1)
    (hu0z : (u0 : ZMod (2 ^ n - K)) = 0) (hw0z : (w0 : ZMod (2 ^ n - K)) = 2 * x)
    (hy : y < 2 ^ n - K)
    (hfit : ∀ k ≤ nS, RecFits n pad tr u0 w0 k) (hnw : RecNoWrap n pad tr u0 w0 nS)
    (hend : recUW n pad tr u0 w0 nS = (1, 1))
    (h : MulExact n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS) :
    (if recM n pad tr u0 w0 0 = true then
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).2
      else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).1)
        = 0 ∧
    (if recM n pad tr u0 w0 0 = true then
        (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).1
      else (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)).2)
        = ((x : ZMod (2 ^ n - K)) * y).val := by
  have hp2 : (2 ^ n - K) % 2 = 1 := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  have : NeZero (2 ^ n - K) := ⟨by omega⟩
  obtain ⟨e1, e2, l1, l2⟩ := mulAB_zmod hn hk hKo hK hu0 hw0 hy hfit hnw hend h (nS - 1) (by omega)
  rw [show nS - (nS - 1) = 0 + 1 by omega] at e1 e2
  have hr := recStep_zmod (N := 2 ^ n - K) (hfit 0 (by omega)).1 (hfit 0 (by omega)).2
    hu0 hw0 (hnw 0 (by omega))
  simp only [recUW] at hr e1 e2
  have hz (c : Prop) [Decidable c] : (if c then -(0 : ZMod (2 ^ n - K)) else 0) = 0 := by
    split_ifs <;> simp
  rw [hu0z, hw0z] at hr
  replace hr := hr.trans (congrArg (HAdd.hAdd (2 * (x : ZMod (2 ^ n - K)))) (hz _))
  rw [add_zero, mul_comm (2 : ZMod (2 ^ n - K))] at hr
  have hx := two_mul_cancel hp2 hr
  unfold recStep at e1 e2
  have hm0 : recM n pad tr u0 w0 0 = gsM (gcdD n pad 0) (gcdT n pad tr 0) u0 w0 := rfl
  rw [hm0]
  generalize hs : mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y nS (nS - 1)
    = s at e1 e2 l1 l2
  split_ifs at e1 e2 ⊢ with hm
  · refine ⟨?_, ?_⟩
    · rw [hu0z, mul_zero] at e2
      rw [← val_of_lt l2, e2, ZMod.val_zero]
    · rw [← val_of_lt l1, e1, hx, mul_comm]
  · refine ⟨?_, ?_⟩
    · rw [hu0z, mul_zero] at e1
      rw [← val_of_lt l1, e1, ZMod.val_zero]
    · rw [← val_of_lt l2, e2, hx, mul_comm]

#verify_clean gcdRecordW_done
#verify_clean divAB_result
#verify_clean mulAB_result
#verify_clean gcdDiv_abW
#verify_clean gcdMul_abW

end FormalRV.Audit.IonQ.Compilation.Run
