import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdValue

/-!
# The record, a replay and the inverse record on words

The point addition runs the record, one replay and the inverse record one after the other.
This module proves that the inverse record undoes the record as a change of the word, and so
that the three together only change the replay's accumulator.

* `shlVal_shrVal`, `guW_gsW`, **`gcdUnstep_gcdStep`**: the inverse step undoes a step on a word
  whose two flags are clear (the descending chain undoes the ascending one; the inverse step's
  arithmetic undoes the step's modulo `2^D`; its two flags recompute to clear).
* `pairS_pairS`, `d6W_c6W`, **`gcdUngroup_gcdGroup`**: the inverse group undoes a group.
* `flipW_flipW`, `flipW_comm`, `xorCW_xorCW`, `shrW_shlS`, `cmplN_add_cmplN`, `notAddNotAdd`,
  **`gcdUnrecord_gcdRecord`**: the inverse record undoes the record on a word on which the
  record's six flag wires are clear before each group (`recOk`, the record's own condition).
* `abW_comm`, `GcdLay`, `RecExact`, **`gcdDiv_round`**, **`gcdMul_round`**: from a word whose GCD
  registers hold `x`, with `0` and `y` in the operand and the accumulator, the record, the
  division or the multiplication and the inverse record leave `y·x⁻¹` or `x·y` in the
  accumulator and the rest of the word as it was.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.QParamSpec.BasisCarryTree (carryAtB)

/-! ## A step undone -/

theorem shlVal_lt (D V : Nat) : shlVal D V < 2 ^ D := by
  unfold shlVal cmplN
  split_ifs
  · have := Nat.two_pow_pos D; omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos D)

/-- **The descending chain undoes the ascending one** on a register of `D ≥ 1` bits. -/
theorem shlVal_shrVal {D : Nat} (hD : 1 ≤ D) (V : Nat) : shlVal D (shrVal D V) = V % 2 ^ D := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < D
  · rw [testBit_shlVal hi, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_left rfl, testBit_shrVal (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right h0, testBit_shrVal (by omega), ite_eq_right (by omega), testBit_shrVal (by omega),
        ite_eq_left (by omega), show i - 1 + 1 = i by omega, ← Bool.xor_assoc, Bool.xor_self,
        Bool.false_xor]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (shlVal_lt D _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos D))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **The inverse step's arithmetic undoes the step's** modulo `2^D`. -/
theorem guW_gsW {D : Nat} (hD : 1 ≤ D) {U W : Nat} (hW : W < 2 ^ D) :
    xorAll (!gsA U W) D (U + xorAll (!gsA U W) D (shlVal D (gsW D U W))) % 2 ^ D = W := by
  unfold gsW
  rw [shlVal_shrVal hD]
  generalize gsA U W = a
  have hN := Nat.two_pow_pos D
  generalize hN' : 2 ^ D = N at hW hN ⊢
  cases a
  · simp only [Bool.not_false, xorAll, ite_true, Bool.false_eq_true, ite_false, cmplN]
    rw [hN']
    have h1 := Nat.div_add_mod (U + W) N
    have hr := Nat.mod_lt (U + W) hN
    generalize (U + W) % N = r at h1 hr ⊢
    generalize (U + W) / N = q at h1
    rw [Nat.mod_eq_of_lt hr]
    have e : U + (N - 1 - r) = N * q + (N - 1 - W) := by omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Bool.not_true, xorAll, Bool.false_eq_true, ite_false, ite_true, cmplN]
    rw [hN', Nat.mod_eq_of_lt hW]
    have h1 := Nat.div_add_mod (U + (N - 1 - W)) N
    have hr := Nat.mod_lt (U + (N - 1 - W)) hN
    generalize (U + (N - 1 - W)) % N = r at h1 hr ⊢
    generalize (U + (N - 1 - W)) / N = q at h1
    rw [Nat.mod_eq_of_lt (show N - 1 - r < N by omega)]
    have e : U + (N - 1 - r) = N * q + W := by omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hW]

set_option maxHeartbeats 4000000 in
/-- **An inverse step undoes a step** on a word whose two flags are clear. -/
theorem gcdUnstep_gcdStep {D T uB wB zA : Nat} (hD : 2 ≤ D) (huw : uB + D ≤ wB ∨ wB + D ≤ uB)
    (huz : uB + D ≤ zA ∨ zA + 2 ≤ uB) (hwz : wB + D ≤ zA ∨ zA + 2 ≤ wB) {g : Word}
    (h0 : g zA = false) (h1 : g (zA + 1) = false) :
    gcdUnstepW D T uB wB zA (gcdStepW D T uB wB zA g) = g := by
  have hU := regVal_lt uB D g
  have hW := regVal_lt wB D g
  generalize hUd : regVal uB D g = U at hU
  generalize hWd : regVal wB D g = W at hW
  have hUn : (if gsM D T U W = true then gsW D U W else U) < 2 ^ D := by
    split_ifs; exact gsW_lt _ _ _; exact hU
  have hWn : (if gsM D T U W = true then U else gsW D U W) < 2 ^ D := by
    split_ifs; exact hU; exact gsW_lt _ _ _
  have e1 : gcdStepW D T uB wB zA g = gcdWr D uB wB zA (bit2 (gsA U W) (gsM D T U W))
      (if gsM D T U W = true then U else gsW D U W)
      (if gsM D T U W = true then gsW D U W else U) g := by
    unfold gcdStepW; rw [hUd, hWd]
  rw [e1]
  generalize hg1 : gcdWr D uB wB zA (bit2 (gsA U W) (gsM D T U W))
    (if gsM D T U W = true then U else gsW D U W)
    (if gsM D T U W = true then gsW D U W else U) g = g1
  have r0 : g1 zA = gsA U W := by rw [← hg1, gcdWr_z0, bit2_0]
  have r1 : g1 (zA + 1) = gsM D T U W := by rw [← hg1, gcdWr_z1, bit2_1]
  have ru : regVal uB D g1 = if gsM D T U W = true then gsW D U W else U := by
    rw [regVal_eq_mod (a := if gsM D T U W = true then gsW D U W else U)
      (fun i hi ↦ by rw [← hg1]; exact gcdWr_u hi (by omega) (by omega)), Nat.mod_eq_of_lt hUn]
  have rw' : regVal wB D g1 = if gsM D T U W = true then U else gsW D U W := by
    rw [regVal_eq_mod (a := if gsM D T U W = true then U else gsW D U W)
      (fun i hi ↦ by rw [← hg1]; exact gcdWr_w hi (by omega)), Nat.mod_eq_of_lt hWn]
  have gu : guU (gsM D T U W) (if gsM D T U W = true then gsW D U W else U)
      (if gsM D T U W = true then U else gsW D U W) = U := by
    unfold guU; split_ifs <;> rfl
  have gx : guX (gsM D T U W) (if gsM D T U W = true then gsW D U W else U)
      (if gsM D T U W = true then U else gsW D U W) = gsW D U W := by
    unfold guX; split_ifs <;> rfl
  have gw := guW_gsW (by omega) (U := U) hW
  unfold gcdUnstepW
  rw [r0, r1, ru, rw']
  unfold guM guA guW
  rw [gu, gx]
  generalize hGW : xorAll (!gsA U W) D (U + xorAll (!gsA U W) D (shlVal D (gsW D U W))) = GW at gw
  have hm : xor (gsM D T U W) (gsA U W && carryAtB (U >>> (D - T))
      (cmplN T (gsW D U W >>> (D - T))) T) = false := by
    unfold gsM; rw [Bool.xor_self]
  have hbit : ∀ k < D, GW.testBit k = W.testBit k := fun k hk ↦ by
    rw [← gw, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  have hb1 : GW.testBit 1 = W.testBit 1 := hbit 1 (by omega)
  have ha : xor (xor (gsA U W) (U.testBit 1)) (GW.testBit 1) = false := by
    rw [hb1]; unfold gsA
    cases U.testBit 1 <;> cases W.testBit 1 <;> rfl
  rw [hm, ha]
  funext v
  unfold gcdWr
  by_cases hz : zA ≤ v ∧ v < zA + 2
  · rw [seg_in hz.1 hz.2]
    rcases (by omega : v = zA ∨ v = zA + 1) with rfl | rfl
    · rw [Nat.sub_self, h0]; rfl
    · rw [show zA + 1 - zA = 1 by omega, h1]; rfl
  · rw [seg_out (by omega)]
    by_cases hw : wB ≤ v ∧ v < wB + D
    · rw [seg_in hw.1 hw.2, hbit _ (by omega), ← hWd, regVal_testBit _ _ (by omega),
        show wB + (v - wB) = v by omega]
    · rw [seg_out (by omega)]
      by_cases hu : uB ≤ v ∧ v < uB + D
      · rw [seg_in hu.1 hu.2, ← hUd, regVal_testBit _ _ (by omega),
          show uB + (v - uB) = v by omega]
      · rw [seg_out (by omega), ← hg1, gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]

/-! ## A group undone -/

/-- **The reversed loop of `CX` pairs undoes the loop.** -/
theorem pairS_pairS {P Q : Nat → Nat} {k : Nat} (hPQ : ∀ i < k, ∀ i' < k, P i ≠ Q i')
    (hPP : ∀ i < k, ∀ i' < k, P i = P i' → i = i') (hQQ : ∀ i < k, ∀ i' < k, Q i = Q i' → i = i')
    (h : Word) : pairS Q P (pairS P Q h k) k = h := by
  have hQP : ∀ i < k, ∀ i' < k, Q i ≠ P i' := fun i hi i' hi' e ↦ hPQ i' hi' i hi e.symm
  funext v
  by_cases hv1 : ∃ i < k, v = P i
  · obtain ⟨i, hi, rfl⟩ := hv1
    rw [pairS_Q hQP hPP hQQ i hi, pairS_P hPQ hPP i hi, pairS_Q hPQ hQQ hPP i hi,
      ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · by_cases hv2 : ∃ i < k, v = Q i
    · obtain ⟨i, hi, rfl⟩ := hv2
      rw [pairS_P hQP hQQ i hi, pairS_P hPQ hPP i hi]
    · have hne : ∀ i < k, v ≠ P i ∧ v ≠ Q i :=
        fun i hi ↦ ⟨fun e ↦ hv1 ⟨i, hi, e⟩, fun e ↦ hv2 ⟨i, hi, e⟩⟩
      rw [pairS_off _ _ _ k (fun i hi ↦ ⟨(hne i hi).2, (hne i hi).1⟩), pairS_off _ _ _ k hne]

/-- **Decompressing undoes compressing.** -/
theorem d6W_c6W (zB : Nat) (x : Word) : d6W zB (c6W zB x) = x := by
  have r : ∀ i < 6, c6W zB x (zB + i) =
      c6bits (x zB) (x (zB + 1)) (x (zB + 2)) (x (zB + 3)) (x (zB + 4)) (x (zB + 5)) i :=
    fun i hi ↦ by unfold c6W; rw [seg_at hi]
  have r0 : c6W zB x zB =
      c6bits (x zB) (x (zB + 1)) (x (zB + 2)) (x (zB + 3)) (x (zB + 4)) (x (zB + 5)) 0 := by
    have := r 0 (by omega); rwa [Nat.add_zero] at this
  unfold d6W
  rw [r0, r 1 (by omega), r 2 (by omega), r 3 (by omega), r 4 (by omega), r 5 (by omega), d6_c6]
  unfold c6W
  rw [seg_idem, ← seg6_self zB x]

set_option maxHeartbeats 4000000 in
/-- **An inverse group undoes a group** on a word whose six flag wires are clear. -/
theorem gcdUngroup_gcdGroup {n pad tr M nG uB wB zB j : Nat} (L : RecLay n pad M nG uB wB zB)
    (hj : j < nG) (hD : ∀ t < 3, 2 ≤ gcdD n pad (3 * j + t)) {g : Word}
    (hz : ∀ i < 6, g (zB + i) = false) :
    gcdUngroupW n pad tr M j uB wB zB (gcdGroupW n pad tr M j uB wB zB g) = g := by
  have uw := L.uw; have uz := L.uz; have wz := L.wz
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have hDM : ∀ t < 3, gcdD n pad (3 * j + t) ≤ M := fun t ht ↦ by
    have := L.top; unfold gcdD; omega
  have hPQ : ∀ i < 5, ∀ i' < 5, zB + i ≠ flagWire M j uB wB i' := by
    intro i hi i' hi' e
    obtain ⟨q, hq, e' | e'⟩ := flagWire_mem' (uB := uB) (wB := wB) (hM i' hi') <;> rw [e'] at e <;>
      omega
  have hQQ : ∀ i < 5, ∀ i' < 5, flagWire M j uB wB i = flagWire M j uB wB i' → i = i' :=
    fun i hi i' hi' e ↦ by have := flagWire_inj2 uw (hM i hi) (hM i' hi') e; omega
  have hPP : ∀ i < 5, ∀ i' < 5, zB + i = zB + i' → i = i' := fun _ _ _ _ e ↦ by omega
  unfold gcdGroupW gcdUngroupW
  have hfs : fetchW M j uB wB zB (storeW M j uB wB zB (c6W zB (gcdStepW (gcdD n pad (3 * j + 2))
      (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4) (gcdStepW (gcdD n pad (3 * j + 1))
      (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2) (gcdStepW (gcdD n pad (3 * j))
      (gcdT n pad tr (3 * j)) uB wB zB g))))) = c6W zB (gcdStepW (gcdD n pad (3 * j + 2))
      (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4) (gcdStepW (gcdD n pad (3 * j + 1))
      (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2) (gcdStepW (gcdD n pad (3 * j))
      (gcdT n pad tr (3 * j)) uB wB zB g))) := by
    unfold fetchW storeW
    exact pairS_pairS hPQ hPP hQQ _
  rw [hfs, d6W_c6W]
  have D0 := hD 0 (by omega); have D1 := hD 1 (by omega); have D2 := hD 2 (by omega)
  have M0 := hDM 0 (by omega); have M1 := hDM 1 (by omega); have M2 := hDM 2 (by omega)
  simp only [Nat.add_zero] at D0 M0
  have off : ∀ (D T zA : Nat) (x : Word) (v : Nat), (v < zA ∨ zA + 2 ≤ v) →
      (v < wB ∨ wB + D ≤ v) → (v < uB ∨ uB + D ≤ v) → gcdStepW D T uB wB zA x v = x v :=
    fun D T zA x v h1 h2 h3 ↦ gcdWr_off _ _ _ _ _ _ _ _ h1 h2 h3
  rw [gcdUnstep_gcdStep D2 (by omega) (by omega) (by omega)
      (by rw [off _ _ _ _ _ (by omega) (by omega) (by omega), off _ _ _ _ _ (by omega) (by omega)
        (by omega)]; exact hz 4 (by omega))
      (by rw [off _ _ _ _ _ (by omega) (by omega) (by omega), off _ _ _ _ _ (by omega) (by omega)
        (by omega)]; exact hz 5 (by omega)),
    gcdUnstep_gcdStep D1 (by omega) (by omega) (by omega)
      (by rw [off _ _ _ _ _ (by omega) (by omega) (by omega)]; exact hz 2 (by omega))
      (by rw [off _ _ _ _ _ (by omega) (by omega) (by omega)]; exact hz 3 (by omega)),
    gcdUnstep_gcdStep D0 (by omega) (by omega) (by omega)
      (by have := hz 0 (by omega); rwa [Nat.add_zero] at this) (hz 1 (by omega))]

/-! ## The record undone -/

theorem flipW_flipW (q : Nat) (g : Word) : flipW q (flipW q g) = g := by
  funext u
  unfold flipW
  by_cases h : u = q
  · subst h; rw [update_eq, update_eq, Bool.not_not]
  · rw [update_neq _ _ _ _ h, update_neq _ _ _ _ h]

theorem flipW_comm {a b : Nat} (h : a ≠ b) (g : Word) :
    flipW a (flipW b g) = flipW b (flipW a g) := by
  funext u
  simp only [flipW, update_apply]
  split_ifs <;> simp_all

theorem xorCW_xorCW (b n C : Nat) (g : Word) : xorCW b n C (xorCW b n C g) = g := by
  unfold xorCW
  rw [seg_congr (a' := fun k ↦ g (b + k)) (fun k hk ↦ by
    rw [seg_at hk, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]), seg_idem]
  exact seg_self fun _ _ ↦ rfl

/-- **The ascending chain undoes the descending one.** -/
theorem shrW_shlS (b m : Nat) (g : Word) : shrW b m (shlS b m m g) = g := by
  have hb : shlS b m m g b = g (b + m) := by
    unfold shlS; rw [Nat.sub_self, Nat.add_zero, ite_eq_right (by omega), ite_eq_left rfl]
  have hi : ∀ i < m, shlS b m m g (b + i + 1) = xor (g (b + m)) (g (b + i)) := by
    intro i hi
    unfold shlS; rw [Nat.sub_self, Nat.add_zero, ite_eq_left (by omega),
      show b + i + 1 - 1 = b + i by omega]
  have ho : ∀ u, (u < b ∨ b + m < u) → shlS b m m g u = g u := by
    intro u hu
    unfold shlS; rw [Nat.sub_self, Nat.add_zero, ite_eq_right (by omega), ite_eq_right (by omega)]
  funext u
  unfold shrW
  by_cases hu : b ≤ u ∧ u < b + (m + 1)
  · rw [seg_in hu.1 hu.2, hb]
    by_cases hlt : u - b < m
    · rw [ite_eq_left hlt, hi _ hlt, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor,
        show b + (u - b) = u by omega]
    · rw [ite_eq_right hlt, show u = b + m by omega]
  · rw [seg_out (by omega), ho u (by omega)]

/-- The complement of a sum with a complement: `¬(a + ¬(a + b)) = b` on `N` bits. -/
theorem cmplN_add_cmplN {N A B : Nat} (hB : B < 2 ^ N) : cmplN N (A + cmplN N (A + B)) = B := by
  unfold cmplN
  have hN := Nat.two_pow_pos N
  generalize hN' : 2 ^ N = P at hB hN ⊢
  have h1 := Nat.div_add_mod (A + B) P
  have hr := Nat.mod_lt (A + B) hN
  generalize (A + B) % P = r at h1 hr ⊢
  generalize (A + B) / P = q at h1
  have e : A + (P - 1 - r) = P * q + (P - 1 - B) := by omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The complement of a register written over a word. -/
theorem notW_seg {b N : Nat} (x : Nat) (h : Word) :
    notW b N (seg b N x.testBit h) = seg b N (cmplN N x).testBit h := by
  unfold notW
  rw [seg_congr (a' := (cmplN N x).testBit) (fun k hk ↦ by rw [seg_at hk, testBit_cmplN hk]),
    seg_idem]

/-- **The preparation's addition undone**: `w` complemented, `u` added, complemented again. -/
theorem notAddNotAdd {a b N : Nat} (d : a + N ≤ b ∨ b + N ≤ a) (h : Word) :
    notW b N (addW a b N (notW b N (addW a b N h))) = h := by
  have hA : ∀ x : Nat, regVal a N (seg b N x.testBit h) = regVal a N h := fun x ↦
    regVal_congr fun i hi ↦ by rw [seg_out (by omega)]
  generalize hAd : regVal a N h = A at hA
  generalize hBd : regVal b N h = B
  have hBl : B < 2 ^ N := hBd ▸ regVal_lt b N h
  have h1 : addW a b N h = seg b N (A + B).testBit h := by unfold addW; rw [hAd, hBd]
  rw [h1, notW_seg]
  have e2 : regVal b N (seg b N (cmplN N (A + B)).testBit h) = cmplN N (A + B) := by
    rw [regVal_eq_mod (fun i hi ↦ seg_at hi), Nat.mod_eq_of_lt (by
      unfold cmplN; have := Nat.two_pow_pos N; omega)]
  have h3 : addW a b N (seg b N (cmplN N (A + B)).testBit h) =
      seg b N (A + cmplN N (A + B)).testBit h := by
    unfold addW; rw [hA, e2, seg_idem]
  rw [h3, notW_seg, cmplN_add_cmplN hBl]
  exact seg_self fun i hi ↦ by rw [← hBd, regVal_testBit _ _ hi]

set_option maxHeartbeats 4000000 in
/-- **The inverse of the record undoes the record**, on a word on which the record's six flag
wires are clear before each group. -/
theorem gcdUnrecord_gcdRecord {n pad tr M nG K uB wB zB : Nat} (L : RecLay n pad M nG uB wB zB)
    (hnG : 1 ≤ nG) (hD : ∀ k < 3 * nG, 2 ≤ gcdD n pad k) {g : Word}
    (hok : recOk n pad tr M nG K uB wB zB g) :
    gcdUnrecordW n pad tr M nG K uB wB zB (gcdRecordW n pad tr M nG K uB wB zB g) = g := by
  have uw := L.uw; have top := L.top
  unfold gcdUnrecordW gcdRecordW
  rw [flipW_comm (a := uB) (b := wB) (by omega), flipW_flipW uB, flipW_flipW wB]
  have hgrp : ∀ j < nG, ∀ h : Word, (∀ i < 6, h (zB + i) = false) →
      gcdUngroupW n pad tr M j uB wB zB (gcdGroupW n pad tr M j uB wB zB h) = h :=
    fun j hj h hz ↦ gcdUngroup_gcdGroup (tr := tr) L hj (fun t ht ↦ hD _ (by omega)) hz
  rw [show nG = (nG - 1) + 1 by omega]
  show xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2) (notW wB (n + 2)
    (iterW (gcdUngroupsW n pad tr M (nG - 1 + 1) uB wB zB) (nG - 1)
      (gcdUngroupW n pad tr M (nG - 1 + 1 - 1) uB wB zB
        (gcdGroupW n pad tr M (nG - 1) uB wB zB
          (iterW (gcdGroupsW n pad tr M uB wB zB) (nG - 1) (gcdPreW n K uB wB g))))))))) = g
  rw [Nat.add_sub_cancel, hgrp (nG - 1) (by omega) _ (hok (nG - 1) (by omega))]
  have hiter : ∀ m ≤ nG - 1, iterW (gcdUngroupsW n pad tr M (nG - 1 + 1) uB wB zB) m
      (iterW (gcdGroupsW n pad tr M uB wB zB) (nG - 1) (gcdPreW n K uB wB g)) =
      iterW (gcdGroupsW n pad tr M uB wB zB) (nG - 1 - m) (gcdPreW n K uB wB g) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      show gcdUngroupW n pad tr M (nG - 1 + 1 - 2 - m) uB wB zB
        (iterW (gcdUngroupsW n pad tr M (nG - 1 + 1) uB wB zB) m _) = _
      rw [ih (by omega), show nG - 1 + 1 - 2 - m = nG - 1 - (m + 1) by omega,
        show nG - 1 - m = nG - 1 - (m + 1) + 1 by omega]
      exact hgrp _ (by omega) _ (hok _ (by omega))
  rw [hiter (nG - 1) (le_refl _), Nat.sub_self]
  show xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2) (notW wB (n + 2)
    (addW uB wB (n + 2) (shlS wB n n (xorCW uB n (2 ^ n - K) g))))))) = g
  rw [notAddNotAdd (by omega), shrW_shlS, xorCW_xorCW]

/-! ## Record, replay, inverse record -/

/-- **A change that leaves the operand and the accumulator, and does not read them, commutes
with writing them.** -/
theorem abW_comm {n aB bB A B : Nat} {X : Word → Word} (hA : OffRec aB n X)
    (hB : OffRec bB (n + 1) X) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB) (x : Word) :
    X (abW n aB bB A B x) = abW n aB bB A B (X x) := by
  funext u
  by_cases ha : aB ≤ u ∧ u < aB + n
  · rw [hA.keep _ u ha.1 ha.2]
    unfold abW
    rw [seg_out (by omega), seg_in ha.1 ha.2, seg_out (by omega), seg_in ha.1 ha.2]
  · by_cases hb : bB ≤ u ∧ u < bB + (n + 1)
    · rw [hB.keep _ u hb.1 hb.2]
      unfold abW
      rw [seg_in hb.1 hb.2, seg_in hb.1 hb.2]
    · rw [abW_off _ (by omega) (by omega)]
      unfold abW
      rw [hB.blind _ (seg aB n A.testBit x) (fun v hv ↦ seg_out hv) u (by omega),
        hA.blind _ x (fun v hv ↦ seg_out hv) u (by omega)]

/-- The registers of the record and of the replays, apart. -/
structure GcdLay (n pad M nG uB wB zB aB bB : Nat) : Prop where
  rl : RecLay n pad M nG uB wB zB
  pl : RplLay n M uB wB zB aB bB

theorem GcdLay.recOff {n pad M nG uB wB zB aB bB : Nat} (L : GcdLay n pad M nG uB wB zB aB bB)
    (tr K : Nat) :
    OffRec aB n (gcdRecordW n pad tr M nG K uB wB zB) ∧
      OffRec bB (n + 1) (gcdRecordW n pad tr M nG K uB wB zB) := by
  have := L.pl.au; have := L.pl.aw; have := L.pl.az; have := L.pl.bu; have := L.pl.bw
  have := L.pl.bz
  have hjM : ∀ j < nG, (5 * j + 4) / 2 < M := fun j hj ↦ by have := L.rl.fl j hj; omega
  exact ⟨gcdRecordW_offRec L.rl.top hjM (by unfold Disj; omega) (by unfold Disj; omega)
      (by unfold Disj; omega),
    gcdRecordW_offRec L.rl.top hjM (by unfold Disj; omega) (by unfold Disj; omega)
      (by unfold Disj; omega)⟩

theorem GcdLay.unrecOff {n pad M nG uB wB zB aB bB : Nat} (L : GcdLay n pad M nG uB wB zB aB bB)
    (hnG : 1 ≤ nG) (tr K : Nat) :
    OffRec aB n (gcdUnrecordW n pad tr M nG K uB wB zB) ∧
      OffRec bB (n + 1) (gcdUnrecordW n pad tr M nG K uB wB zB) := by
  have := L.pl.au; have := L.pl.aw; have := L.pl.az; have := L.pl.bu; have := L.pl.bw
  have := L.pl.bz
  have hjM : ∀ j < nG, (5 * j + 4) / 2 < M := fun j hj ↦ by have := L.rl.fl j hj; omega
  exact ⟨gcdUnrecordW_offRec L.rl.top hnG hjM (by unfold Disj; omega) (by unfold Disj; omega)
      (by unfold Disj; omega),
    gcdUnrecordW_offRec L.rl.top hnG hjM (by unfold Disj; omega) (by unfold Disj; omega)
      (by unfold Disj; omega)⟩

/-- When the record of `x` and the replay from `y` are exact: the integer record fits every
width, does not wrap and ends at `(1, 1)`, and the replay's steps are exact. -/
def RecExact (n pad tr K nG x : Nat) : Prop :=
  (∀ k ≤ 3 * nG, RecFits n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)) k) ∧
    RecNoWrap n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)) (3 * nG) ∧
    recUW n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)) (3 * nG) = (1, 1)

set_option maxHeartbeats 4000000 in
/-- **The recorded division on words**: from a word whose GCD registers hold `x` and are clear
otherwise, with `0` and `y` in the operand and the accumulator, the record, the division and
the inverse record leave `y·x⁻¹` in the accumulator and the rest as it was, when the record and
the division are exact and the record's flag wires are clear before each group. -/
theorem gcdDiv_round {n pad tr kap del tau nFix K M nG uB wB zB aB bB x y : Nat}
    {c : ZMod (2 ^ n - K)} (tape : Nat → Bool) (L : GcdLay n pad M nG uB wB zB aB bB)
    (hn : 1 ≤ n) (hk : kap ≤ n) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hnG : 1 ≤ nG)
    (hD : ∀ k ≤ 3 * nG, 2 ≤ gcdD n pad k) (hx : x < 2 ^ n) (hy : y < 2 ^ n - K)
    (hc : c * x = y) (hR : RecExact n pad tr K nG x)
    (hdv : DivExact n kap tau nFix K (recA n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)))
      (recM n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K))) y (3 * nG))
    {g : Word} (hg : RecStart M uB wB zB x g) (hok : recOk n pad tr M nG K uB wB zB g)
    (hA : ∀ i < n, g (aB + i) = false) (hB : ∀ i < n + 1, g (bB + i) = y.testBit i) :
    gcdUnrecordW n pad tr M nG K uB wB zB
        ((gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).X
          (gcdRecordW n pad tr M nG K uB wB zB g)) =
      seg bB (n + 1) c.val.testBit g := by
  obtain ⟨hfit, hnw, hend⟩ := hR
  have hK1 : 1 ≤ K := by omega
  have hp : (2 ^ n - K) % 2 = 1 := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  have hu0z : ((2 ^ n - K : ℕ) : ZMod (2 ^ n - K)) = 0 := ZMod.natCast_self _
  have hw0z : ((2 * x + (2 ^ n - K) : ℕ) : ZMod (2 ^ n - K)) = 2 * x := by
    push_cast; rw [hu0z, add_zero]
  have hDone := gcdRecordW_done (tr := tr) L.rl hK1 hK hx (by have := hD (3 * nG) le_rfl; omega)
    hfit hend hg
  obtain ⟨F1, -, -, F4, F5⟩ := hDone
  have := L.pl.au; have := L.pl.aw; have := L.pl.az; have := L.pl.bu; have := L.pl.bw
  have := L.pl.bz; have ab := L.pl.ab
  generalize hRd : gcdRecordW n pad tr M nG K uB wB zB g = R at F1 F4 F5
  have hRab : abW n aB bB 0 y R = R := by
    unfold abW
    rw [seg_self (b := aB) (n := n) (a := (0 : Nat).testBit) (f := R)
        (fun i hi ↦ by rw [F5 _ (by omega) (by omega) (by omega), hA i hi]; simp),
      seg_self (b := bB) (n := n + 1) (a := y.testBit) (f := R)
        (fun i hi ↦ by rw [F5 _ (by omega) (by omega) (by omega), hB i hi])]
  have hz := divAB_zmod (tau := tau) (nFix := nFix) hn hk hKo hK (by omega) (by omega) hu0z hw0z
    hy hc hfit hnw hdv
  obtain ⟨r1, r2⟩ := divAB_result (tau := tau) (nFix := nFix) hn hk hKo hK (by omega) (by omega)
    (by omega) hu0z hw0z hy hc hfit hnw hend hdv
  rw [← hRab, gcdDiv_abW tape L.rl L.pl hnG F4 F1 (by omega)
      (fun k h1 h2 ↦ ⟨by have := (hz k h1 h2).2.2.1; omega, by have := (hz k h1 h2).2.2.2; omega⟩)
      (by rw [r1, r2]),
    r2, abW_comm (L.unrecOff hnG tr K).1 (L.unrecOff hnG tr K).2 ab, ← hRd,
    gcdUnrecord_gcdRecord L.rl hnG (fun k hk ↦ hD k (by omega)) hok]
  unfold abW
  rw [seg_self (a := (0 : Nat).testBit) (fun i hi ↦ by rw [hA i hi]; simp)]

set_option maxHeartbeats 4000000 in
/-- **The recorded multiplication on words**: from a word whose GCD registers hold `x` and are
clear otherwise, with `0` and `y` in the operand and the accumulator, the record, the
multiplication and the inverse record leave `x·y` in the accumulator and the rest as it was,
when the record and the multiplication are exact and the record's flag wires are clear before
each group. -/
theorem gcdMul_round {n pad tr kap del tau nFix K M nG uB wB zB aB bB x y : Nat}
    (tape : Nat → Bool) (L : GcdLay n pad M nG uB wB zB aB bB)
    (hn : 1 ≤ n) (hk : kap ≤ n) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ n) (hnG : 2 ≤ nG)
    (hD : ∀ k ≤ 3 * nG, 2 ≤ gcdD n pad k) (hx : x < 2 ^ n) (hy : y < 2 ^ n - K)
    (hR : RecExact n pad tr K nG x)
    (hml : MulExact n kap tau nFix K (recA n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)))
      (recM n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K))) y (3 * nG))
    {g : Word} (hg : RecStart M uB wB zB x g) (hok : recOk n pad tr M nG K uB wB zB g)
    (hA : ∀ i < n, g (aB + i) = false) (hB : ∀ i < n + 1, g (bB + i) = y.testBit i) :
    gcdUnrecordW n pad tr M nG K uB wB zB
        ((gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).X
          (gcdRecordW n pad tr M nG K uB wB zB g)) =
      seg bB (n + 1) ((x : ZMod (2 ^ n - K)) * y).val.testBit g := by
  obtain ⟨hfit, hnw, hend⟩ := hR
  have hK1 : 1 ≤ K := by omega
  have hp : (2 ^ n - K) % 2 = 1 := by
    have : 2 ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  have hu0z : ((2 ^ n - K : ℕ) : ZMod (2 ^ n - K)) = 0 := ZMod.natCast_self _
  have hw0z : ((2 * x + (2 ^ n - K) : ℕ) : ZMod (2 ^ n - K)) = 2 * x := by
    push_cast; rw [hu0z, add_zero]
  have hDone := gcdRecordW_done (tr := tr) L.rl hK1 hK hx (by have := hD (3 * nG) le_rfl; omega)
    hfit hend hg
  obtain ⟨F1, -, -, F4, F5⟩ := hDone
  have := L.pl.au; have := L.pl.aw; have := L.pl.az; have := L.pl.bu; have := L.pl.bw
  have := L.pl.bz; have ab := L.pl.ab
  generalize hRd : gcdRecordW n pad tr M nG K uB wB zB g = R at F1 F4 F5
  have hRab : abW n aB bB 0 y R = R := by
    unfold abW
    rw [seg_self (b := aB) (n := n) (a := (0 : Nat).testBit) (f := R)
        (fun i hi ↦ by rw [F5 _ (by omega) (by omega) (by omega), hA i hi]; simp),
      seg_self (b := bB) (n := n + 1) (a := y.testBit) (f := R)
        (fun i hi ↦ by rw [F5 _ (by omega) (by omega) (by omega), hB i hi])]
  have hz := mulAB_zmod (tau := tau) (nFix := nFix) hn hk hKo hK (by omega) (by omega) hy hfit
    hnw hend hml
  obtain ⟨r1, r2⟩ := mulAB_result (tau := tau) (nFix := nFix) hn hk hKo hK (by omega) (by omega)
    (by omega) hu0z hw0z hy hfit hnw hend hml
  rw [← hRab, gcdMul_abW tape L.rl L.pl hnG F4 F1
      (fun d hd ↦ ⟨by have := (hz d (by omega)).2.2.1; omega,
        by have := (hz d (by omega)).2.2.2; omega⟩),
    r1, r2, abW_comm (L.unrecOff (by omega) tr K).1 (L.unrecOff (by omega) tr K).2 ab, ← hRd,
    gcdUnrecord_gcdRecord L.rl (by omega) (fun k hk ↦ hD k (by omega)) hok]
  unfold abW
  rw [seg_self (a := (0 : Nat).testBit) (fun i hi ↦ by rw [hA i hi]; simp)]

#verify_clean gcdUnrecord_gcdRecord
#verify_clean gcdDiv_round
#verify_clean gcdMul_round

end FormalRV.Audit.IonQ.Compilation.Run
