import FormalRV.Audit.IonQ.Semantic.Failure.GcdCount

/-!
# The binary GCD's record on every input, at whole-register comparisons

`GcdCount.RB`, the inputs `u ≠ 0` whose record is inexact or not generic, is the premise of the
failure bound that the paper leaves to its Monte Carlo estimate. At the paper's point it is not
zero (the truncated comparisons and the shrinking registers fail on structured inputs). It is zero
at every point whose record compares whole registers, whose registers stay as wide as the record's
worst case, that runs `2n` steps and swaps zero and `p` in the replays' first `n` steps.

* `exStep`, `exUW`: the record on integers: `w` becomes `(w + u)/2` or `(w − u)/2`, whichever is
  odd, and after a subtraction the two are swapped when `w` fell below `u`;
* `recStep_ex`: a step of the circuit's record is that step when its registers fit, are odd, do not
  wrap and the comparison is at least as wide as the registers;
* `WInv`, `wInv_zero`, `wInv_step`: along the record from `(p, 2x + p)` both registers stay odd,
  `u ≤ w ≤ 2x + p`, coprime, `u·(w − u)·2^k ≤ p·2x` (the product halves at each step), and either
  no subtraction has happened (`u = p`, `w = p + 2x/2^k`) or `u < p` and `w ≤ p`, `w = p` only
  before step `n + 1`;
* `exUW_end`, `exUW_sum`, `exUW_lt`: the record is `(1, 1)` from step `2n` on; at every step `k` it
  is `(1, 1)` or its two registers sum below `2^min(n + 2, 2n + 2 − k)`, and at the parameters of
  `WorstPar` they sum below `2^D`;
* `WorstPar`, `recExact_worst`, `recGen_worst`, **`rb_worst`**: at such parameters every input
  `u ≠ 0` has an exact and generic record, so `RB = 0`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.QParamSpec.BasisCarryTree (carryAtB)

/-! ## The record on integers -/

/-- **A step of the record on integers**: `w` becomes `(w + u)/2` under a clear first flag; under
a set one `(w − u)/2`, and the two are swapped when it is below `u`. -/
def exStep (s : Nat × Nat) : Nat × Nat :=
  if gsA s.1 s.2 = true then
    (if (s.2 - s.1) / 2 < s.1 then ((s.2 - s.1) / 2, s.1) else (s.1, (s.2 - s.1) / 2))
  else (s.1, (s.1 + s.2) / 2)

/-- The record on integers from `(p, 2x + p)`: its registers before step `k`. -/
def exUW (p x : Nat) : Nat → Nat × Nat
  | 0 => (p, 2 * x + p)
  | k + 1 => exStep (exUW p x k)

theorem gsA_iff (U W : Nat) : gsA U W = true ↔ W / 2 % 2 ≠ U / 2 % 2 := by
  unfold gsA; rw [testBit_one_iff, testBit_one_iff]
  by_cases h1 : W / 2 % 2 = 1 <;> by_cases h2 : U / 2 % 2 = 1 <;> simp [h1, h2] <;> omega

/-- **A step of the circuit's record is the integer step** when its registers fit `D` bits, are
odd and do not wrap, and its comparison is at least `D` bits wide. -/
theorem recStep_ex {D T U W : Nat} (hU : U < 2 ^ D) (hW : W < 2 ^ D) (hu : U % 2 = 1)
    (hw : W % 2 = 1) (h : NoWrap D U W) (hT : D ≤ T) : recStep D T (U, W) = exStep (U, W) := by
  obtain ⟨e, -⟩ := gsW_eq hU hW hu hw h
  have hW' := gsW_lt D U W
  have hc : carryAtB (U >>> (D - T)) (cmplN T (gsW D U W >>> (D - T))) T =
      decide (gsW D U W < U) := by
    have hDT : D - T = 0 := by omega
    have hT' : 2 ^ D ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hT
    rw [hDT, Nat.shiftRight_zero, Nat.shiftRight_zero, carryAtB_mod]
    unfold cmplN
    rw [Nat.mod_eq_of_lt (by omega : U < 2 ^ T), Nat.mod_eq_of_lt (by omega : gsW D U W < 2 ^ T)]
    have hlt : 2 ^ T - 1 - gsW D U W < 2 ^ T := by omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases hlt' : gsW D U W < U
    · simp only [hlt', decide_true, decide_eq_true_eq]; omega
    · simp only [hlt', decide_false, decide_eq_false_iff_not, not_le]; omega
  unfold recStep exStep gsM
  rw [hc]
  by_cases ha : gsA U W = true
  · rw [ite_eq_left ha] at e
    simp only [ha, Bool.true_and, ↓reduceIte]
    rw [e]
    by_cases hl : (W - U) / 2 < U
    · simp [hl]
    · simp [hl]
  · rw [ite_eq_right ha] at e
    simp only [Bool.not_eq_true] at ha
    simp only [ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [e, Nat.add_comm]

/-! ## The invariant of the record -/

/-- **The invariant of the record on integers** of `x`, `0 < x < p ≤ 2^n`, before step `k`. -/
structure WInv (n p x k : Nat) (s : Nat × Nat) : Prop where
  uo : s.1 % 2 = 1
  wo : s.2 % 2 = 1
  uw : s.1 ≤ s.2
  wp : s.2 ≤ 2 * x + p
  up : s.1 ≤ p
  co : Nat.Coprime s.1 s.2
  pot : s.1 * (s.2 - s.1) * 2 ^ k ≤ p * (2 * x)
  ph : (s.1 = p ∧ 2 ^ k ∣ 2 * x ∧ s.2 = p + 2 * x / 2 ^ k) ∨
    (s.1 < p ∧ s.2 ≤ p ∧ (s.2 = p → k ≤ n))

section Inv

variable {n p x : Nat}

theorem odd_of_prime (hp : p.Prime) (h2 : 2 < p) : p % 2 = 1 := by
  rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact absurd (hp.eq_one_or_self_of_dvd 2 ⟨r, by omega⟩) (by omega)
  · omega

theorem wInv_zero (hp : p.Prime) (h2 : 2 < p) (hx0 : 0 < x) (hxp : x < p) :
    WInv n p x 0 (p, 2 * x + p) := by
  have hpo := odd_of_prime hp h2
  refine ⟨hpo, by omega, by omega, le_refl _, le_refl _, ?_, by simp, Or.inl ⟨rfl, by simp, ?_⟩⟩
  · show Nat.Coprime p (2 * x + p)
    rw [Nat.coprime_add_self_right]
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ ?_
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact absurd (Nat.le_of_dvd hx0 h) (by omega)
  · simp; omega

/-- **The invariant holds along the record.** -/
theorem wInv_step {k : Nat} {s : Nat × Nat} (hpn : p ≤ 2 ^ n) (hxp : x < p)
    (I : WInv n p x k s) : WInv n p x (k + 1) (exStep s) := by
  obtain ⟨u, w⟩ := s
  obtain ⟨uo, wo, uw, wp, up, co, pot, ph⟩ := I
  simp only at uo wo uw wp up co pot ph
  have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hcoD : Nat.Coprime u (w - u) := (Nat.coprime_sub_self_right uw).mpr co
  by_cases ha : gsA u w = true
  · -- a subtraction: `h = (w − u)/2` is odd
    have ha' := (gsA_iff u w).mp ha
    have hd : (w - u) % 4 = 2 := by omega
    have hh : (w - u) = 2 * ((w - u) / 2) := by omega
    have hco : Nat.Coprime u ((w - u) / 2) :=
      Nat.Coprime.coprime_mul_left_right (k := 2) (by rw [← hh]; exact hcoD)
    have hpot : u * ((w - u) / 2) * 2 ^ (k + 1) ≤ p * (2 * x) := by
      rw [hk2]; calc u * ((w - u) / 2) * (2 * 2 ^ k) = u * (2 * ((w - u) / 2)) * 2 ^ k := by ring
        _ = u * (w - u) * 2 ^ k := by rw [← hh]
        _ ≤ _ := pot
    by_cases hl : (w - u) / 2 < u
    · have e : exStep (u, w) = ((w - u) / 2, u) := by
        unfold exStep; simp only [ha, ↓reduceIte, hl]
      rw [e]
      refine ⟨by omega, uo, le_of_lt hl, by omega, by omega, hco.symm, ?_, ?_⟩
      · show (w - u) / 2 * (u - (w - u) / 2) * 2 ^ (k + 1) ≤ p * (2 * x)
        calc (w - u) / 2 * (u - (w - u) / 2) * 2 ^ (k + 1) ≤ (w - u) / 2 * u * 2 ^ (k + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = u * ((w - u) / 2) * 2 ^ (k + 1) := by ring
          _ ≤ _ := hpot
      · right
        rcases ph with ⟨hu, hdv, hw⟩ | ⟨hu, hw, -⟩
        · subst hu
          obtain ⟨e', he⟩ := hdv
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          rw [he, Nat.mul_div_cancel_left _ hpos] at hw
          have he2 : e' % 4 = 2 := by omega
          refine ⟨by omega, le_refl _, fun _ ↦ ?_⟩
          have hxk : 2 ^ k ≤ x := by
            have : 2 * 2 ^ k ≤ 2 ^ k * e' := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
            omega
          have : 2 ^ k < 2 ^ n := by omega
          have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
          omega
        · exact ⟨by omega, by omega, fun h ↦ by omega⟩
    · have e : exStep (u, w) = (u, (w - u) / 2) := by
        unfold exStep; simp only [ha, ↓reduceIte, hl]
      rw [e]
      refine ⟨uo, by omega, by omega, by omega, up, hco, ?_, ?_⟩
      · show u * ((w - u) / 2 - u) * 2 ^ (k + 1) ≤ p * (2 * x)
        exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) hpot
      · right
        rcases ph with ⟨hu, hdv, hw⟩ | ⟨hu, hw, -⟩
        · subst hu
          have : 2 * x / 2 ^ k ≤ 2 * x := Nat.div_le_self _ _
          omega
        · exact ⟨hu, by omega, fun h ↦ by omega⟩
  · -- an addition: `(u + w)/2 = u + (w − u)/2`, odd
    simp only [Bool.not_eq_true] at ha
    have ha' : w / 2 % 2 = u / 2 % 2 := by
      by_contra hne; exact absurd ((gsA_iff u w).mpr hne) (by rw [ha]; simp)
    have hd : (w - u) % 4 = 0 := by omega
    have e : exStep (u, w) = (u, (u + w) / 2) := by
      unfold exStep; simp only [ha, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    have hs : (u + w) / 2 - u = (w - u) / 2 := by omega
    have hco : Nat.Coprime u ((u + w) / 2) := by
      have h1 : Nat.Coprime u (u + w) := by rw [Nat.add_comm]; exact (Nat.coprime_add_self_right).mpr co
      exact Nat.Coprime.coprime_mul_left_right (k := 2) (by rw [show 2 * ((u + w) / 2) = u + w by omega]; exact h1)
    refine ⟨uo, by omega, by omega, by omega, up, hco, ?_, ?_⟩
    · rw [hs, hk2]
      calc u * ((w - u) / 2) * (2 * 2 ^ k) = u * (2 * ((w - u) / 2)) * 2 ^ k := by ring
        _ = u * (w - u) * 2 ^ k := by rw [show 2 * ((w - u) / 2) = w - u by omega]
        _ ≤ _ := pot
    · rcases ph with ⟨hu, hdv, hw⟩ | ⟨hu, hw, -⟩
      · left
        subst hu
        obtain ⟨e', he⟩ := hdv
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        rw [he, Nat.mul_div_cancel_left _ hpos] at hw
        have he4 : e' % 4 = 0 := by omega
        obtain ⟨e2, he2⟩ : ∃ e2, e' = 2 * e2 := ⟨e' / 2, by omega⟩
        subst he2
        have hx2 : 2 * x = 2 ^ (k + 1) * e2 := by rw [he, hk2]; ring
        refine ⟨rfl, ⟨e2, hx2⟩, ?_⟩
        rw [hx2, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        omega
      · right; exact ⟨hu, by omega, fun h ↦ by omega⟩

theorem wInv_all (hp : p.Prime) (h2 : 2 < p) (hx0 : 0 < x) (hxp : x < p) (hpn : p ≤ 2 ^ n) :
    ∀ k, WInv n p x k (exUW p x k)
  | 0 => wInv_zero hp h2 hx0 hxp
  | k + 1 => wInv_step hpn hxp (wInv_all hp h2 hx0 hxp hpn k)

/-- When the registers differ, the product bound leaves `k < 2n` and `(u + w)·2^k < 2^(2n+2)`. -/
theorem wInv_sum {k : Nat} {s : Nat × Nat} (hpn : p ≤ 2 ^ n) (hxp : x < p)
    (I : WInv n p x k s) (hd : s.1 < s.2) :
    k < 2 * n ∧ (s.1 + s.2) * 2 ^ k < 2 ^ (2 * n + 2) := by
  obtain ⟨u, w⟩ := s
  obtain ⟨uo, wo, uw, wp, up, co, pot, ph⟩ := I
  simp only at uo wo uw wp up co pot ph hd ⊢
  have hu1 : 1 ≤ u := by omega
  have hd2 : 2 ≤ w - u := by omega
  have hpx : p * (2 * x) < 2 ^ (2 * n + 1) := by
    have h1 : 2 * x < 2 ^ (n + 1) := by rw [pow_succ]; omega
    calc p * (2 * x) < 2 ^ n * 2 ^ (n + 1) :=
          Nat.mul_lt_mul_of_le_of_lt hpn h1 (by omega)
      _ = 2 ^ (2 * n + 1) := by rw [← pow_add]; congr 1; omega
  have hud : 2 ≤ u * (w - u) := le_trans hd2 (Nat.le_mul_of_pos_left _ hu1)
  have hk : 2 * 2 ^ k < 2 ^ (2 * n + 1) :=
    lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right _ hud) pot) hpx
  have hk' : k < 2 * n := by
    have : 2 ^ (k + 1) < 2 ^ (2 * n + 1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
    omega
  refine ⟨hk', ?_⟩
  -- `u + w = 2u + d ≤ u·d + 2` for `u ≥ 1`, `d ≥ 2`
  have hsum : u + w ≤ u * (w - u) + 2 := by
    obtain ⟨a, rfl⟩ : ∃ a, u = a + 1 := ⟨u - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, w = a + b + 3 := ⟨w - a - 3, by omega⟩
    rw [show a + b + 3 - (a + 1) = b + 2 by omega]
    nlinarith
  have hk2 : 2 * 2 ^ k ≤ 2 ^ (2 * n) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (u + w) * 2 ^ k ≤ (u * (w - u) + 2) * 2 ^ k := Nat.mul_le_mul_right _ hsum
    _ = u * (w - u) * 2 ^ k + 2 * 2 ^ k := by ring
    _ < 2 ^ (2 * n + 1) + 2 ^ (2 * n) := by omega
    _ ≤ 2 ^ (2 * n + 2) := by rw [pow_succ, pow_succ]; omega

/-- **From step `2n` on the record is `(1, 1)`.** -/
theorem exUW_end (hp : p.Prime) (h2 : 2 < p) (hx0 : 0 < x) (hxp : x < p) (hpn : p ≤ 2 ^ n)
    {k : Nat} (hk : 2 * n ≤ k) : exUW p x k = (1, 1) := by
  have I := wInv_all hp h2 hx0 hxp hpn k
  have he : (exUW p x k).1 = (exUW p x k).2 := by
    by_contra hne
    have := (wInv_sum hpn hxp I (lt_of_le_of_ne I.uw hne)).1
    omega
  have h1 : (exUW p x k).1 = 1 := by
    have := I.co; rw [← he] at this; exact (Nat.coprime_self _).mp this
  exact Prod.ext h1 (he ▸ h1)

/-- **The record's registers fit `min(n + 2, 2n + 2 − k)` bits and sum below it**, or are both
`1`. -/
theorem exUW_sum (hp : p.Prime) (h2 : 2 < p) (hx0 : 0 < x) (hxp : x < p) (hpn : p ≤ 2 ^ n)
    (k : Nat) :
    exUW p x k = (1, 1) ∨
      ((exUW p x k).1 + (exUW p x k).2 < 2 ^ (n + 2) ∧
        (exUW p x k).1 + (exUW p x k).2 < 2 ^ (2 * n + 2 - k)) := by
  have I := wInv_all hp h2 hx0 hxp hpn k
  by_cases hd : (exUW p x k).1 < (exUW p x k).2
  · right
    obtain ⟨hk, hs⟩ := wInv_sum hpn hxp I hd
    refine ⟨?_, ?_⟩
    · have : (exUW p x k).1 + (exUW p x k).2 ≤ 2 * x + 2 * p := by have := I.wp; have := I.up; omega
      have : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      omega
    · have e : 2 ^ (2 * n + 2) = 2 ^ (2 * n + 2 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
      rw [e] at hs
      exact Nat.lt_of_mul_lt_mul_right hs
  · left
    have he : (exUW p x k).1 = (exUW p x k).2 := le_antisymm I.uw (by omega)
    have h1 : (exUW p x k).1 = 1 := by
      have := I.co; rw [← he] at this; exact (Nat.coprime_self _).mp this
    exact Prod.ext h1 (he ▸ h1)

end Inv

/-! ## The circuit's record at whole-register comparisons -/

/-- **The parameters at which the record is exact on every input**: a field of more than two
elements, registers at step `k` of at least `min(n + 2, 2n + 2 − k)` and two bits, comparisons on
the whole register, `2n` steps or more, and the zero/p swap on the first `n` steps or more. -/
structure WorstPar (P : WinPar) : Prop where
  two : 2 < 2 ^ P.nb - P.K
  wide : ∀ k ≤ 3 * P.gG, 2 ≤ gcdD P.nb P.gPad k ∧
    min (P.nb + 2) (2 * P.nb + 2 - k) ≤ gcdD P.nb P.gPad k
  cmp : P.nb + 2 ≤ P.gTr
  steps : 2 * P.nb ≤ 3 * P.gG
  fix : P.nb ≤ P.gFix

section Worst

variable {P : WinPar}

theorem gcdD_le_gcdT (W : WorstPar P) (k : Nat) :
    gcdD P.nb P.gPad k ≤ gcdT P.nb P.gPad P.gTr k := by
  have := W.cmp; unfold gcdD gcdT; omega

/-- At such parameters the registers before each step sum below `2^D`. -/
theorem exUW_lt (W : WorstPar P) (hp : (2 ^ P.nb - P.K).Prime) {x : Nat} (hx0 : 0 < x)
    (hxp : x < 2 ^ P.nb - P.K) {k : Nat} (hk : k ≤ 3 * P.gG) :
    (exUW (2 ^ P.nb - P.K) x k).1 + (exUW (2 ^ P.nb - P.K) x k).2 <
      2 ^ gcdD P.nb P.gPad k := by
  obtain ⟨hD2, hDm⟩ := W.wide k hk
  rcases exUW_sum (n := P.nb) hp W.two hx0 hxp (Nat.sub_le _ _) k with h | ⟨h1, h2⟩
  · rw [h]
    have : 2 ^ 2 ≤ 2 ^ gcdD P.nb P.gPad k := Nat.pow_le_pow_right (by norm_num) hD2
    simp only; omega
  · rcases le_total (P.nb + 2) (2 * P.nb + 2 - k) with hm | hm
    · rw [min_eq_left hm] at hDm
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hDm)
    · rw [min_eq_right hm] at hDm
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hDm)

/-- **The circuit's record is the record on integers** at such parameters. -/
theorem recUW_ex (W : WorstPar P) (hp : (2 ^ P.nb - P.K).Prime) {x : Nat} (hx0 : 0 < x)
    (hxp : x < 2 ^ P.nb - P.K) :
    ∀ k ≤ 3 * P.gG, recUW P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * x + (2 ^ P.nb - P.K)) k =
      exUW (2 ^ P.nb - P.K) x k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := recUW_ex W hp hx0 hxp k (by omega)
    have I := wInv_all (n := P.nb) hp W.two hx0 hxp (Nat.sub_le _ _) k
    have hs := exUW_lt W hp hx0 hxp (k := k) (by omega)
    show recStep _ _ (recUW _ _ _ _ _ k) = exStep (exUW _ x k)
    rw [ih]
    have hnw : NoWrap (gcdD P.nb P.gPad k) (exUW (2 ^ P.nb - P.K) x k).1
        (exUW (2 ^ P.nb - P.K) x k).2 := by
      unfold NoWrap; split_ifs
      · exact I.uw
      · exact hs
    exact recStep_ex (by omega) (by omega) I.uo I.wo hnw (gcdD_le_gcdT W k)

/-- **The record of every input is exact** at such parameters. -/
theorem recExact_worst (W : WorstPar P) (hp : (2 ^ P.nb - P.K).Prime) {x : Nat} (hx0 : 0 < x)
    (hxp : x < 2 ^ P.nb - P.K) : RecExact P.nb P.gPad P.gTr P.K P.gG x := by
  have he := recUW_ex W hp hx0 hxp
  refine ⟨fun k hk ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · have hs := exUW_lt W hp hx0 hxp hk
    unfold RecFits; rw [he k hk]; omega
  · have I := wInv_all (n := P.nb) hp W.two hx0 hxp (Nat.sub_le _ _) i
    have hs := exUW_lt W hp hx0 hxp (k := i) (by omega)
    rw [he i (by omega)]
    unfold NoWrap; split_ifs
    · exact I.uw
    · exact hs
  · rw [he _ (le_refl _)]
    exact exUW_end hp W.two hx0 hxp (Nat.sub_le _ _) W.steps

theorem natCast_zmod_zero {p a : Nat} (h : ((a : Nat) : ZMod p) = 0) : p ∣ a :=
  (ZMod.natCast_eq_zero_iff a p).mp h

/-- **The record of every input is generic** at such parameters: no register pair is zero
modulo `p`, no sum under an addition, and `w` is not zero under a subtraction past the replays'
first `n` steps. -/
theorem recGen_worst (W : WorstPar P) (hp : (2 ^ P.nb - P.K).Prime) {x : Nat} (hx0 : 0 < x)
    (hxp : x < 2 ^ P.nb - P.K) : RecGen P x := by
  set p := 2 ^ P.nb - P.K with hpd
  intro k hk1 hk
  have he : rUW P x k = exUW p x k := recUW_ex W hp hx0 hxp k (by omega)
  have I := wInv_all (n := P.nb) hp W.two hx0 hxp (Nat.sub_le _ _) k
  obtain ⟨uo, wo, uw, wp, up, co, pot, ph⟩ := I
  have h2 := W.two
  have hpo := odd_of_prime hp h2
  -- in the first phase `w = p + e`, `0 < e < 2p` even, so `p ∤ w`; in the second `0 < u < p`
  have hw1 : (exUW p x k).1 = p → ¬ p ∣ (exUW p x k).2 := by
    intro hu hdv
    rcases ph with ⟨-, ⟨e', he'⟩, hw⟩ | ⟨hu', -, -⟩
    · rw [he', Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at hw
      have hpos : 0 < e' := by
        rcases Nat.eq_zero_or_pos e' with h0 | h0
        · rw [h0, Nat.mul_zero] at he'; omega
        · exact h0
      have hle : 2 ^ k * e' ≤ 2 * x := le_of_eq he'.symm
      have he2 : e' ≤ 2 * x := le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hle
      obtain ⟨c, hc⟩ := hdv
      have hc3 : c < 3 := by
        by_contra hc'; have := Nat.mul_le_mul_left p (not_lt.mp hc'); omega
      interval_cases c <;> omega
    · omega
  rw [he]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun _ h ↦ ?_, fun hfix _ h ↦ ?_⟩
  · have hu := natCast_zmod_zero h0
    have hw := natCast_zmod_zero h1
    rcases ph with ⟨hu', -, -⟩ | ⟨hu', -, -⟩
    · exact hw1 hu' hw
    · have := Nat.le_of_dvd (by omega) hu; omega
  · have hs : p ∣ (exUW p x k).1 + (exUW p x k).2 := natCast_zmod_zero (by push_cast; exact h)
    rcases ph with ⟨hu', ⟨e', he'⟩, hw⟩ | ⟨hu', hw', -⟩
    · rw [he', Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at hw
      have hpos : 0 < e' := by
        rcases Nat.eq_zero_or_pos e' with h0 | h0
        · rw [h0, Nat.mul_zero] at he'; omega
        · exact h0
      have he2 : e' ≤ 2 * x :=
        le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (le_of_eq he'.symm)
      obtain ⟨c, hc⟩ := hs
      have hc4 : c < 4 := by
        by_contra hc'; have := Nat.mul_le_mul_left p (not_lt.mp hc'); omega
      interval_cases c <;> omega
    · obtain ⟨c, hc⟩ := hs
      have hc2 : c < 2 := by
        by_contra hc'; have := Nat.mul_le_mul_left p (not_lt.mp hc'); omega
      interval_cases c <;> omega
  · have hw := natCast_zmod_zero h
    have hfx := W.fix
    rcases ph with ⟨hu', -, -⟩ | ⟨hu', hw', hwn⟩
    · exact hw1 hu' hw
    · have := Nat.le_of_dvd (by omega) hw
      have := hwn (by omega)
      omega

open scoped Classical in
/-- **At such parameters no record fails**: `RB = 0`. -/
theorem rb_worst (W : WorstPar P) [hp : Fact (2 ^ P.nb - P.K).Prime] : RB P = 0 := by
  unfold RB
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ ⟨hu, hbad⟩
  have hv0 : 0 < u.val := by
    rcases Nat.eq_zero_or_pos u.val with h | h
    · exact absurd ((ZMod.val_eq_zero u).mp h) hu
    · exact h
  have hvp : u.val < 2 ^ P.nb - P.K := ZMod.val_lt u
  exact hbad ⟨recExact_worst W hp.out hv0 hvp, recGen_worst W hp.out hv0 hvp⟩

end Worst

#verify_clean rb_worst

end FormalRV.Audit.IonQ.Failure
