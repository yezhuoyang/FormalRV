import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdValue

/-!
# The recorded GCD's replays leave no sign

`GcdParts` states the division and the multiplication on the words on which no step's wrap
addition leaves a sign (the parts' conditions `divStepOk`, `mulStepOk`, conjoined along the
run).  This module reads those conditions on the integer replays of `GcdValue`: each is that a
step's wrap addition compares as it carries, on the replay's registers.

* `DivSign`, `MulSign`: the conditions on the integer replays (`divAB`, `mulAB`).
* `divStep_P`, `mulStep_P`: a step's condition on a word holding its registers.
* `divGroup_P`, **`gcdDiv_P`**, `mulGroup_P`, **`gcdMul_P`**: the division and the
  multiplication leave no sign when their integer replays do.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder

/-! ## The replays' conditions for no sign -/

/-- **When the division's steps leave no sign**: each step's wrap addition compares as it
carries. -/
def DivSign (n kap del tau nFix K : Nat) (fa fm : Nat → Bool) (y nS : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < nS → wrapOk n kap del 0 K (divAB n kap tau nFix K fa fm y k).1
    (xorLow (fa k) n (fixLow n tau (nFix + 1 - k) K (fa k) (divAB n kap tau nFix K fa fm y k).2))

/-- **When the multiplication's steps leave no sign.** -/
def MulSign (n kap del tau nFix K : Nat) (fa fm : Nat → Bool) (y nS : Nat) : Prop :=
  ∀ d, d + 1 < nS → wrapOk n kap del 0 K
    (cswapA (fm (nS - 1 - d)) (mulAB n kap tau nFix K fa fm y nS d).1
      (mulAB n kap tau nFix K fa fm y nS d).2)
    (xorLow (!fa (nS - 1 - d)) n (doubleVal n kap K
      (if fm (nS - 1 - d) = true then (mulAB n kap tau nFix K fa fm y nS d).1
        else (mulAB n kap tau nFix K fa fm y nS d).2)))

theorem divStep_P {n kap del tau nFix K aB bB zA zM y k : Nat} {fa fm : Nat → Bool} {g : Word}
    (tape : Nat → Bool) (d : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB)
    (hb0 : (divAB n kap tau nFix K fa fm y k).1 < 2 ^ n)
    (hb1 : (divAB n kap tau nFix K fa fm y k).2 < 2 ^ n)
    (ha : g zA = fa k) (hza : zA < aB ∨ aB + n ≤ zA) (hzb : zA < bB ∨ bB + (n + 1) ≤ zA)
    (hs : wrapOk n kap del 0 K (divAB n kap tau nFix K fa fm y k).1
      (xorLow (fa k) n (fixLow n tau (nFix + 1 - k) K (fa k)
        (divAB n kap tau nFix K fa fm y k).2))) :
    (divPart tape n kap del tau (nFix + 1 - k) K aB bB zA zM).P
      (abW n aB bB (divAB n kap tau nFix K fa fm y k).1
        (divAB n kap tau nFix K fa fm y k).2 g) := by
  show divStepOk n kap del tau (nFix + 1 - k) K aB bB zA _
  unfold divStepOk
  rw [regVal_eq_mod (fun i hi ↦ abW_A g d hi), Nat.mod_eq_of_lt hb0,
    regVal_eq_mod (fun i hi ↦ abW_B g hi), Nat.mod_eq_of_lt (by rw [pow_succ]; omega),
    abW_off g hza hzb, ha]
  exact hs

theorem mulStep_P {n kap del tau nFix K aB bB zA zM y nS d : Nat} {fa fm : Nat → Bool} {g : Word}
    (tape : Nat → Bool) (d' : aB + n ≤ bB ∨ bB + (n + 1) ≤ aB)
    (hb0 : (mulAB n kap tau nFix K fa fm y nS d).1 < 2 ^ n)
    (hb1 : (mulAB n kap tau nFix K fa fm y nS d).2 < 2 ^ n)
    (ha : g zA = fa (nS - 1 - d)) (hm : g zM = fm (nS - 1 - d))
    (hza : zA < aB ∨ aB + n ≤ zA) (hzb : zA < bB ∨ bB + (n + 1) ≤ zA)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM)
    (hs : wrapOk n kap del 0 K
      (cswapA (fm (nS - 1 - d)) (mulAB n kap tau nFix K fa fm y nS d).1
        (mulAB n kap tau nFix K fa fm y nS d).2)
      (xorLow (!fa (nS - 1 - d)) n (doubleVal n kap K
        (if fm (nS - 1 - d) = true then (mulAB n kap tau nFix K fa fm y nS d).1
          else (mulAB n kap tau nFix K fa fm y nS d).2)))) :
    (mulPart tape n kap del tau (nFix + 1 - (nS - 1 - d)) K aB bB zA zM).P
      (abW n aB bB (mulAB n kap tau nFix K fa fm y nS d).1
        (mulAB n kap tau nFix K fa fm y nS d).2 g) := by
  show mulStepOk n kap del K aB bB zA zM _
  unfold mulStepOk
  rw [regVal_eq_mod (fun i hi ↦ abW_A g d' hi), Nat.mod_eq_of_lt hb0,
    regVal_eq_mod (fun i hi ↦ abW_B g hi), Nat.mod_eq_of_lt (by rw [pow_succ]; omega),
    abW_off g hza hzb, abW_off g hma hmb, ha, hm, cswapB_lt _ hb0 hb1]
  exact hs

set_option maxHeartbeats 8000000 in
/-- **A group of the division after the first leaves no sign** when its three steps do. -/
theorem divGroup_P {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y j : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hj : j < nG) (hj1 : 1 ≤ j) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ k, 3 * j ≤ k → k ≤ 3 * j + 3 →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n)
    (hs : DivSign n kap del tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)) :
    (divGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).P
        (abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j)).1 (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
          (3 * j)).2 g) := by
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, -⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hj hz hf
  unfold divGroupPart
  rw [Part.after_P, Part.after_P, Part.thenW_P, fetchW_abW R hM, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) = G
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at z0 z1 z2
  simp only [Part.iter_P_succ, Part.iter_P_zero, Part.iter_X_succ, Part.iter_X_zero]
  have e0 := divStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (k := 3 * j) (g := G) (zA := zB) (zM := zB + 1) ab (by omega) (hb _ (by omega) (by omega)).1
    (hb _ (by omega) (by omega)).2 (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
    z0.1 z0.2 (by omega) (by omega) (by omega) (by omega)
  have e1 := divStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (k := 3 * j + 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab (by omega)
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 (hb _ (by omega) (by omega)).1
    (hb _ (by omega) (by omega)).2 z1.1 (by rw [show zB + 3 = zB + 2 + 1 by omega]; exact z1.2)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · show (divPart tape n kap del tau (nFix + 1 - 3 * j) K aB bB zB (zB + 1)).P _
    exact divStep_P tape ab (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 z0.1
      (by omega) (by omega) (hs _ (by omega) (by omega))
  · show (divPart tape n kap del tau (nFix + 1 - (3 * j + 1)) K aB bB (zB + 2) (zB + 3)).P
      ((divPart tape n kap del tau (nFix + 1 - 3 * j) K aB bB zB (zB + 1)).X _)
    show (divPart tape n kap del tau (nFix + 1 - (3 * j + 1)) K aB bB (zB + 2) (zB + 3)).P
      (divStepW n kap tau (nFix + 1 - 3 * j) K aB bB zB (zB + 1) _)
    rw [e0]
    exact divStep_P tape ab (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 z1.1
      (by omega) (by omega) (hs _ (by omega) (by omega))
  · show (divPart tape n kap del tau (nFix + 1 - (3 * j + 2)) K aB bB (zB + 4) (zB + 5)).P
      (divStepW n kap tau (nFix + 1 - (3 * j + 1)) K aB bB (zB + 2) (zB + 3)
        (divStepW n kap tau (nFix + 1 - 3 * j) K aB bB zB (zB + 1) _))
    rw [e0, e1]
    exact divStep_P tape ab (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2
      (by rw [show zB + 4 = zB + 2 * 2 by omega]; exact z2.1) (by omega) (by omega)
      (hs _ (by omega) (by omega))

set_option maxHeartbeats 8000000 in
/-- **The division leaves no sign** when each of its steps' wrap additions compares as it
carries. -/
theorem gcdDiv_P {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hnG : 1 ≤ nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hy : y < 2 ^ n)
    (hb : ∀ k, 1 ≤ k → k ≤ 3 * nG →
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).1 < 2 ^ n ∧
      (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y k).2 < 2 ^ n)
    (hs : DivSign n kap del tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)) :
    (gcdDivPart tape n kap del tau nFix K M nG uB wB zB aB bB).P (abW n aB bB 0 y g) := by
  have hM0 : ∀ i < 5, (5 * 0 + i) / 2 < M := fun i hi ↦ by have := L.fl 0 hnG; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, hst⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hnG hz (hf 0 hnG)
  unfold gcdDivPart
  rw [Part.after_P, Part.after_P, Part.after_P, Part.then_P, Part.then_P, Part.after_P,
    Part.after_P, Part.thenW_P, fetchW_abW R hM0, d6W_abW _ az bz, hd6]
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
  have p1 := divStep_P (nFix := nFix) (k := 1) (g := G) (zA := zB + 2) (zM := zB + 3) tape ab
    (hb 1 (by omega) (by omega)).1
    (hb 1 (by omega) (by omega)).2 z1.1 (by omega) (by omega) (hs 1 (by omega) (by omega))
  have p2 := divStep_P (nFix := nFix) (k := 2) (g := G) (zA := zB + 4) (zM := zB + 5) tape ab
    (hb 2 (by omega) (by omega)).1
    (hb 2 (by omega) (by omega)).2 (by rw [show zB + 4 = zB + 2 * 2 by omega]; exact z2.1)
    (by omega) (by omega) (hs 2 (by omega) (by omega))
  simp only [Nat.add_sub_cancel] at p1
  rw [show nFix + 1 - 2 = nFix - 1 by omega] at p2
  refine ⟨p1, ?_, ?_⟩
  · show (divPart tape n kap del tau (nFix - 1) K aB bB (zB + 4) (zB + 5)).P
      (divStepW n kap tau nFix K aB bB (zB + 2) (zB + 3) _)
    rw [e1]; exact p2
  · show (Part.iter (fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k))
      (nG - 1)).P (storeW M 0 uB wB zB (c6W zB (divStepW n kap tau (nFix - 1) K aB bB (zB + 4)
        (zB + 5) (divStepW n kap tau nFix K aB bB (zB + 2) (zB + 3) _))))
    rw [e1, e2, c6W_abW _ az bz, storeW_abW R hM0, hst]
    have hiter := divIter_X (del := del) tape L R hz hf hb
    have key : ∀ m, m + 1 ≤ nG →
        (Part.iter (fun k ↦ divGroupPart tape n kap del tau nFix K M uB wB zB aB bB (1 + k)) m).P
          (abW n aB bB (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 3).1
            (divAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y 3).2 g) := by
      intro m
      induction m with
      | zero => intro _; rw [Part.iter_P_zero]; trivial
      | succ m ih =>
        intro hm
        rw [Part.iter_P_succ]
        refine ⟨ih (by omega), ?_⟩
        rw [hiter m (by omega)]
        have e := divGroup_P (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
          (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R (j := 1 + m)
          (by omega) (by omega) hz (hf (1 + m) (by omega))
          (fun k h1 h2 ↦ hb k (by omega) (by omega)) hs
        rw [show 3 * (1 + m) = 3 * m + 3 by ring] at e
        exact e
    exact key (nG - 1) (by omega)

set_option maxHeartbeats 8000000 in
/-- **A group of the multiplication between the last and the first leaves no sign** when its
three steps do. -/
theorem mulGroup_P {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y j : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hj : j < nG) (hj1 : 1 ≤ j) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, 3 * (nG - 1 - j) ≤ d → d ≤ 3 * (nG - 1 - j) + 3 →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n)
    (hs : MulSign n kap del tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)) :
    (mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB j).P
        (abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)
          (3 * (nG - 1 - j))).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0)
          y (3 * nG) (3 * (nG - 1 - j))).2 g) := by
  have hM : ∀ i < 5, (5 * j + i) / 2 < M := fun i hi ↦ by have := L.fl j hj; omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  obtain ⟨hd6, -, -⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L hj hz hf
  unfold mulGroupPart
  rw [Part.after_P, Part.after_P, Part.thenW_P, fetchW_abW R hM, d6W_abW _ az bz, hd6]
  generalize hG : seg zB 6 (recBits n pad tr u0 w0 j) (fetchW M j uB wB zB g) = G
  have z0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 0) (by omega)
  have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 1) (by omega)
  have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := j)
    (zB := zB) (fetchW M j uB wB zB g) (t := 2) (by omega)
  rw [hG] at z0 z1 z2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at z0 z1 z2
  simp only [Part.iter_P_succ, Part.iter_P_zero, Part.iter_X_succ, Part.iter_X_zero]
  have k0 : 3 * j + 2 = 3 * nG - 1 - 3 * (nG - 1 - j) := by omega
  have k1 : 3 * j + 1 = 3 * nG - 1 - (3 * (nG - 1 - j) + 1) := by omega
  have k2 : 3 * j = 3 * nG - 1 - (3 * (nG - 1 - j) + 2) := by omega
  have ha0 : G (zB + 4) = recA n pad tr u0 w0 (3 * nG - 1 - 3 * (nG - 1 - j)) := by
    rw [← k0, show zB + 4 = zB + 2 * 2 by omega]; exact z2.1
  have hm0 : G (zB + 5) = recM n pad tr u0 w0 (3 * nG - 1 - 3 * (nG - 1 - j)) := by
    rw [← k0, show zB + 5 = zB + 2 * 2 + 1 by omega]; exact z2.2
  have ha1 : G (zB + 2) = recA n pad tr u0 w0 (3 * nG - 1 - (3 * (nG - 1 - j) + 1)) := by
    rw [← k1]; exact z1.1
  have hm1 : G (zB + 3) = recM n pad tr u0 w0 (3 * nG - 1 - (3 * (nG - 1 - j) + 1)) := by
    rw [← k1, show zB + 3 = zB + 2 + 1 by omega]; exact z1.2
  have ha2 : G zB = recA n pad tr u0 w0 (3 * nG - 1 - (3 * (nG - 1 - j) + 2)) := by
    rw [← k2]; exact z0.1
  have hm2 : G (zB + 1) = recM n pad tr u0 w0 (3 * nG - 1 - (3 * (nG - 1 - j) + 2)) := by
    rw [← k2]; exact z0.2
  have e0 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j)) (g := G) (zA := zB + 4) (zM := zB + 5) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 ha0 hm0
    (by omega) (by omega) (by omega) (by omega)
  have e1 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 3 * (nG - 1 - j) + 1) (g := G) (zA := zB + 2) (zM := zB + 3) ab
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 ha1 hm1
    (by omega) (by omega) (by omega) (by omega)
  have p0 := mulStep_P (del := del) (nS := 3 * nG) (d := 3 * (nG - 1 - j)) (g := G) (zA := zB + 4)
    (zM := zB + 5) tape ab (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 ha0 hm0
    (by omega) (by omega) (by omega) (by omega) (hs _ (by omega))
  have p1 := mulStep_P (del := del) (nS := 3 * nG) (d := 3 * (nG - 1 - j) + 1) (g := G)
    (zA := zB + 2) (zM := zB + 3) tape ab (hb _ (by omega) (by omega)).1
    (hb _ (by omega) (by omega)).2 ha1 hm1 (by omega) (by omega) (by omega) (by omega)
    (hs _ (by omega))
  have p2 := mulStep_P (del := del) (nS := 3 * nG) (d := 3 * (nG - 1 - j) + 2) (g := G)
    (zA := zB) (zM := zB + 1) tape ab (hb _ (by omega) (by omega)).1
    (hb _ (by omega) (by omega)).2 ha2 hm2 (by omega) (by omega) (by omega) (by omega)
    (hs _ (by omega))
  rw [← k0] at e0 p0
  rw [← k1] at e1 p1
  rw [← k2] at p2
  rw [show zB + 4 - 2 * 2 = zB by omega, show zB + 5 - 2 * 2 = zB + 1 by omega,
    show zB + 4 - 2 * 1 = zB + 2 by omega, show zB + 5 - 2 * 1 = zB + 3 by omega,
    show zB + 4 - 2 * 0 = zB + 4 by omega, show zB + 5 - 2 * 0 = zB + 5 by omega,
    show 3 * j + 2 - 2 = 3 * j by omega, show 3 * j + 2 - 1 = 3 * j + 1 by omega,
    show 3 * j + 2 - 0 = 3 * j + 2 by omega]
  refine ⟨⟨⟨trivial, p0⟩, ?_⟩, ?_⟩
  · show (mulPart tape n kap del tau (nFix + 1 - (3 * j + 1)) K aB bB (zB + 2) (zB + 3)).P
      (mulStepW n kap tau (nFix + 1 - (3 * j + 2)) K aB bB (zB + 4) (zB + 5) _)
    rw [e0]; exact p1
  · show (mulPart tape n kap del tau (nFix + 1 - 3 * j) K aB bB zB (zB + 1)).P
      (mulStepW n kap tau (nFix + 1 - (3 * j + 1)) K aB bB (zB + 2) (zB + 3)
        (mulStepW n kap tau (nFix + 1 - (3 * j + 2)) K aB bB (zB + 4) (zB + 5) _))
    rw [e0, e1]; exact p2

set_option maxHeartbeats 16000000 in
/-- **The multiplication leaves no sign** when each of its steps' wrap additions compares as it
carries. -/
theorem gcdMul_P {n pad tr kap del tau nFix K M nG uB wB zB aB bB u0 w0 y : Nat}
    (tape : Nat → Bool) (L : RecLay n pad M nG uB wB zB) (R : RplLay n M uB wB zB aB bB)
    (hnG : 2 ≤ nG) {g : Word} (hz : ∀ i < 6, g (zB + i) = false)
    (hf : ∀ j < nG, ∀ i < 5, g (flagWire M j uB wB i) = recFlag n pad tr u0 w0 j i)
    (hb : ∀ d, d + 1 ≤ 3 * nG →
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).1 < 2 ^ n ∧
      (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) d).2 < 2 ^ n)
    (hs : MulSign n kap del tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG)) :
    (gcdMulPart tape n kap del tau nFix K M nG uB wB zB aB bB).P (abW n aB bB 0 y g) := by
  have hM0 : ∀ i < 5, (5 * 0 + i) / 2 < M := fun i hi ↦ by have := L.fl 0 (by omega); omega
  have hML : ∀ i < 5, (5 * (nG - 1) + i) / 2 < M := fun i hi ↦ by
    have := L.fl (nG - 1) (by omega); omega
  have ab := R.ab; have az := R.az; have bz := R.bz
  unfold gcdMulPart
  rw [Part.after_P, Part.after_P, Part.after_P, Part.then_P, Part.then_P, Part.then_P,
    Part.after_P, Part.after_P, Part.then_P, Part.after_P, Part.after_P, Part.then_P,
    Part.thenW_P, cxRegW_abW0 g ab]
  -- the last group
  obtain ⟨hdL, -, hstL⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L
    (show nG - 1 < nG by omega) hz (hf (nG - 1) (by omega))
  rw [show abW n aB bB y y g = abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0)
      (recM n pad tr u0 w0) y (3 * nG) 0).1 (mulAB n kap tau nFix K (recA n pad tr u0 w0)
      (recM n pad tr u0 w0) y (3 * nG) 0).2 g from rfl, fetchW_abW R hML, d6W_abW _ az bz, hdL]
  generalize hGL : seg zB 6 (recBits n pad tr u0 w0 (nG - 1)) (fetchW M (nG - 1) uB wB zB g) = Gq
    at hstL
  have zl0 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := nG - 1)
    (zB := zB) (fetchW M (nG - 1) uB wB zB g) (t := 0) (by omega)
  have zl1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := nG - 1)
    (zB := zB) (fetchW M (nG - 1) uB wB zB g) (t := 1) (by omega)
  have zl2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := nG - 1)
    (zB := zB) (fetchW M (nG - 1) uB wB zB g) (t := 2) (by omega)
  rw [hGL] at zl0 zl1 zl2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at zl0 zl1 zl2
  have la0 : Gq (zB + 4) = recA n pad tr u0 w0 (3 * nG - 1 - 0) := by
    rw [show 3 * nG - 1 - 0 = 3 * (nG - 1) + 2 by omega, show zB + 4 = zB + 2 * 2 by omega]
    exact zl2.1
  have lm0 : Gq (zB + 5) = recM n pad tr u0 w0 (3 * nG - 1 - 0) := by
    rw [show 3 * nG - 1 - 0 = 3 * (nG - 1) + 2 by omega,
      show zB + 5 = zB + 2 * 2 + 1 by omega]
    exact zl2.2
  have la1 : Gq (zB + 2) = recA n pad tr u0 w0 (3 * nG - 1 - (0 + 1)) := by
    rw [show 3 * nG - 1 - (0 + 1) = 3 * (nG - 1) + 1 by omega]; exact zl1.1
  have lm1 : Gq (zB + 3) = recM n pad tr u0 w0 (3 * nG - 1 - (0 + 1)) := by
    rw [show 3 * nG - 1 - (0 + 1) = 3 * (nG - 1) + 1 by omega, show zB + 3 = zB + 2 + 1 by omega]
    exact zl1.2
  have la2 : Gq zB = recA n pad tr u0 w0 (3 * nG - 1 - (0 + 1 + 1)) := by
    rw [show 3 * nG - 1 - (0 + 1 + 1) = 3 * (nG - 1) by omega]; exact zl0.1
  have lm2 : Gq (zB + 1) = recM n pad tr u0 w0 (3 * nG - 1 - (0 + 1 + 1)) := by
    rw [show 3 * nG - 1 - (0 + 1 + 1) = 3 * (nG - 1) by omega]; exact zl0.2
  have ea := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 0) (g := Gq) (zA := zB + 4) (zM := zB + 5) ab
    (hb _ (by omega)).1 (hb _ (by omega)).2 la0 lm0 (by omega) (by omega) (by omega) (by omega)
  have eb := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 0 + 1) (g := Gq) (zA := zB + 2) (zM := zB + 3) ab
    (hb _ (by omega)).1 (hb _ (by omega)).2 la1 lm1 (by omega) (by omega) (by omega) (by omega)
  have ec := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
    (nS := 3 * nG) (d := 0 + 1 + 1) (g := Gq) (zA := zB) (zM := zB + 1) ab
    (hb _ (by omega)).1 (hb _ (by omega)).2 la2 lm2 (by omega) (by omega) (by omega) (by omega)
  have pa := mulStep_P (del := del) (nS := 3 * nG) (d := 0) (g := Gq) (zA := zB + 4)
    (zM := zB + 5) tape ab (hb _ (by omega)).1 (hb _ (by omega)).2 la0 lm0
    (by omega) (by omega) (by omega) (by omega) (hs _ (by omega))
  have pb := mulStep_P (del := del) (nS := 3 * nG) (d := 0 + 1) (g := Gq) (zA := zB + 2)
    (zM := zB + 3) tape ab (hb _ (by omega)).1 (hb _ (by omega)).2 la1 lm1
    (by omega) (by omega) (by omega) (by omega) (hs _ (by omega))
  have pc := mulStep_P (del := del) (nS := 3 * nG) (d := 0 + 1 + 1) (g := Gq) (zA := zB)
    (zM := zB + 1) tape ab (hb _ (by omega)).1 (hb _ (by omega)).2 la2 lm2
    (by omega) (by omega) (by omega) (by omega) (hs _ (by omega))
  simp only [Nat.sub_zero, Nat.zero_add, Nat.reduceAdd] at ea eb ec pa pb pc
  rw [show 3 * nG - 1 - 1 = 3 * nG - 2 by omega] at eb pb
  rw [show 3 * nG - 1 - 2 = 3 * nG - 3 by omega] at ec pc
  refine ⟨pa, ?_, ?_, ?_, ?_⟩
  · show (mulPart tape n kap del tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)).P
      (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5) _)
    rw [ea]; exact pb
  · show (mulPart tape n kap del tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)).P
      (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
        (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5) _))
    rw [ea, eb]; exact pc
  · show (Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
      (nG - 1 - (1 + k))) (nG - 2)).P (storeW M (nG - 1) uB wB zB (c6W zB
        (mulStepW n kap tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)
          (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
            (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5) _)))))
    rw [ea, eb, ec, c6W_abW _ az bz, storeW_abW R hML, hstL]
    have hiter := mulIter_X (del := del) tape L R hz hf hb
    have key : ∀ m, m + 2 ≤ nG →
        (Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M uB wB zB aB bB
          (nG - 1 - (1 + k))) m).P
          (abW n aB bB (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y
            (3 * nG) 3).1
            (mulAB n kap tau nFix K (recA n pad tr u0 w0) (recM n pad tr u0 w0) y (3 * nG) 3).2
            g) := by
      intro m
      induction m with
      | zero => intro _; rw [Part.iter_P_zero]; trivial
      | succ m ih =>
        intro hm
        rw [Part.iter_P_succ]
        refine ⟨ih (by omega), ?_⟩
        rw [hiter m (by omega)]
        have e := mulGroup_P (tr := tr) (u0 := u0) (w0 := w0) (y := y) (kap := kap) (del := del)
          (tau := tau) (nFix := nFix) (K := K) (aB := aB) (bB := bB) tape L R
          (j := nG - 1 - (1 + m)) (by omega) (by omega) hz (hf _ (by omega))
          (fun d h1 h2 ↦ hb d (by omega)) hs
        rw [show 3 * (nG - 1 - (nG - 1 - (1 + m))) = 3 * m + 3 by omega] at e
        exact e
    exact key (nG - 2) (by omega)
  · -- the first group
    show (mulPart tape n kap del tau (nFix - 1) K aB bB (zB + 4) (zB + 5)).P
        (d6W zB (fetchW M 0 uB wB zB ((Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M
          uB wB zB aB bB (nG - 1 - (1 + k))) (nG - 2)).X (storeW M (nG - 1) uB wB zB (c6W zB
        (mulStepW n kap tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)
          (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
            (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5) _)))))))) ∧
      (mulPart tape n kap del tau nFix K aB bB (zB + 2) (zB + 3)).P
        (mulStepW n kap tau (nFix - 1) K aB bB (zB + 4) (zB + 5)
        (d6W zB (fetchW M 0 uB wB zB ((Part.iter (fun k ↦ mulGroupPart tape n kap del tau nFix K M
          uB wB zB aB bB (nG - 1 - (1 + k))) (nG - 2)).X (storeW M (nG - 1) uB wB zB (c6W zB
        (mulStepW n kap tau (nFix + 1 - (3 * nG - 3)) K aB bB zB (zB + 1)
          (mulStepW n kap tau (nFix + 1 - (3 * nG - 2)) K aB bB (zB + 2) (zB + 3)
            (mulStepW n kap tau (nFix + 1 - (3 * nG - 1)) K aB bB (zB + 4) (zB + 5) _)))))))))
    rw [ea, eb, ec, c6W_abW _ az bz, storeW_abW R hML, hstL,
      mulIter_X (del := del) tape L R hz hf hb (nG - 2) (by omega),
      show 3 * (nG - 2) + 3 = 3 * nG - 3 by omega]
    obtain ⟨hd0, -, -⟩ := flags_fetch (tr := tr) (u0 := u0) (w0 := w0) L (show 0 < nG by omega)
      hz (hf 0 (by omega))
    rw [fetchW_abW R hM0, d6W_abW _ az bz, hd0]
    generalize hG0 : seg zB 6 (recBits n pad tr u0 w0 0) (fetchW M 0 uB wB zB g) = G0
    have z1 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
      (zB := zB) (fetchW M 0 uB wB zB g) (t := 1) (by omega)
    have z2 := recBits_seg (n := n) (pad := pad) (tr := tr) (u0 := u0) (w0 := w0) (j := 0)
      (zB := zB) (fetchW M 0 uB wB zB g) (t := 2) (by omega)
    rw [hG0] at z1 z2
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] at z1 z2
    have a0 : G0 (zB + 4) = recA n pad tr u0 w0 (3 * nG - 1 - (3 * nG - 3)) := by
      rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show zB + 4 = zB + 2 * 2 by omega]
      exact z2.1
    have m0 : G0 (zB + 5) = recM n pad tr u0 w0 (3 * nG - 1 - (3 * nG - 3)) := by
      rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega,
        show zB + 5 = zB + 2 * 2 + 1 by omega]
      exact z2.2
    have a1 : G0 (zB + 2) = recA n pad tr u0 w0 (3 * nG - 1 - (3 * nG - 3 + 1)) := by
      rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega]; exact z1.1
    have m1 : G0 (zB + 3) = recM n pad tr u0 w0 (3 * nG - 1 - (3 * nG - 3 + 1)) := by
      rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega, show zB + 3 = zB + 2 + 1 by omega]
      exact z1.2
    have e4 := mulStep_abW (n := n) (kap := kap) (tau := tau) (nFix := nFix) (K := K) (y := y)
      (nS := 3 * nG) (d := 3 * nG - 3) (g := G0) (zA := zB + 4) (zM := zB + 5) ab
      (hb _ (by omega)).1 (hb _ (by omega)).2 a0 m0 (by omega) (by omega) (by omega) (by omega)
    have p4 := mulStep_P (del := del) (nS := 3 * nG) (d := 3 * nG - 3) (g := G0) (zA := zB + 4)
      (zM := zB + 5) tape ab (hb _ (by omega)).1 (hb _ (by omega)).2 a0 m0
      (by omega) (by omega) (by omega) (by omega) (hs _ (by omega))
    have p5 := mulStep_P (del := del) (nS := 3 * nG) (d := 3 * nG - 3 + 1) (g := G0)
      (zA := zB + 2) (zM := zB + 3) tape ab (hb _ (by omega)).1 (hb _ (by omega)).2 a1 m1
      (by omega) (by omega) (by omega) (by omega) (hs _ (by omega))
    rw [show 3 * nG - 1 - (3 * nG - 3) = 2 by omega, show nFix + 1 - 2 = nFix - 1 by omega]
      at e4 p4
    rw [show 3 * nG - 1 - (3 * nG - 3 + 1) = 1 by omega, Nat.add_sub_cancel] at p5
    refine ⟨p4, ?_⟩
    rw [e4]; exact p5

#verify_clean gcdDiv_P
#verify_clean gcdMul_P

end FormalRV.Audit.IonQ.Compilation.Run
