import FormalRV.Audit.IonQ.Semantic.Failure.WindowCount

/-!
# The registers on which a step of the recorded GCD's replays fails

The division and the multiplication replay the record step by step (`Run/GcdValue.divAB`,
`mulAB`).  On reduced registers `(A, B)` a step is exact and leaves no sign
(`Run/GcdArith.DivStepExact`, `MulStepExact`, and the phase comparison of `Run/GcdSign`) outside
`DivBad`, `MulBad` (`divStep_ok`, `mulStep_ok`).  Each of their disjuncts places one residue of
the field (`B`, `A ± B`, `A + 2·B`, `A − 2·B`, `2·B`) in a window, or asks that both registers be
zero.  With `p = 2^n − K` and `h = 2^(n − del)`:

* `Bad9` (of `WindowCount`): a sum lands in `[p, 2^n)`, or adding `K` after its carry overflows the
  low `kap` bits;
* `Bad3`: adding `K` after a difference's carry overflows the low bits;
* `OddLow`: the halving of an odd register borrows;
* `TopBad`: the swap of zero and the modulus fires on a register other than those two, or a sum
  lands in `(p, p + K)`;
* the phase comparison's addend lies within `h` of the register's top.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open FormalRV.Audit.IonQ.Compilation.Run

/-- The facts of the parameters the replays' failing registers use. -/
structure GcdFacts (P : WinPar) : Prop where
  K1 : 1 ≤ P.K
  Ko : P.K % 2 = 1
  Kk : P.K ≤ 2 ^ P.kap
  kd : P.kap + P.del ≤ P.nb
  d1 : 1 ≤ P.del
  taun : P.tau ≤ P.nb
  top : topAll P.nb P.tau (2 ^ P.nb - P.K) = true

/-- Adding `K` after a difference's carry overflows the low bits: `s ≥ 1`, `s − 1` the sum
modulo `2^n`. -/
def Bad3 (P : WinPar) (s : Nat) : Prop := 1 ≤ s ∧ 2 ^ P.kap ≤ (s - 1) % 2 ^ P.kap + P.K

/-- An odd register whose low `kap` bits are below `K`: its halving borrows. -/
def OddLow (P : WinPar) (s : Nat) : Prop := s % 2 = 1 ∧ s % 2 ^ P.kap < P.K

/-- The swap of zero and the modulus fires on a nonzero residue, or a sum is `s + p`, `s`
nonzero below `K`. -/
def TopBad (P : WinPar) (s : Nat) : Prop :=
  (s ≠ 0 ∧ topAll P.nb P.tau s = true) ∨ (1 ≤ s ∧ s < P.K)

variable {P : WinPar}

/-- A number below twice the modulus, reduced. -/
theorem mod_lt_two {a q : Nat} (h : a < 2 * q) : a % q = if a < q then a else a - q := by
  split_ifs with ha
  · exact Nat.mod_eq_of_lt ha
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

namespace GcdFacts

variable (F : GcdFacts P)
include F

theorem kn : P.kap ≤ P.nb := by have := F.kd; omega

theorem n1 : 1 ≤ P.nb := by have := F.kd; have := F.d1; omega

theorem Qh : 2 ^ P.kap ≤ 2 ^ (P.nb - P.del) :=
  Nat.pow_le_pow_right (by norm_num) (by have := F.kd; omega)

theorem hN : 2 * 2 ^ (P.nb - P.del) ≤ 2 ^ P.nb := by
  rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by have := F.kd; have := F.d1; omega)

theorem KN : P.K + 2 ^ (P.nb - P.del) ≤ 2 ^ P.nb := by
  have := F.Kk; have := F.Qh; have := F.hN; omega

/-- The modulus is odd. -/
theorem podd : (2 ^ P.nb - P.K) % 2 = 1 := by
  have : 2 ^ P.nb % 2 = 0 := by
    rw [show P.nb = (P.nb - 1) + 1 by have := F.n1; omega, pow_succ, Nat.mul_mod_left]
  have := F.KN; have := F.Ko; have := Nat.two_pow_pos (P.nb - P.del); omega

end GcdFacts

/-! ## A step of the division -/

/-- **The registers on which a step of the division fails**: the swap of zero and the modulus
firing on a nonzero `B`; without the flag the sum `A + B` in `Bad9`, with it the difference
`A − B` in `Bad3`; both registers zero; the register halved (`A + B` or `B − A`) in `OddLow`; the
phase comparison's addend (`B` or its complement) within `h` of the top. -/
def DivBad (P : WinPar) (fix : Nat) (z : Bool) (A B : Nat) : Prop :=
  (fix ≠ 0 ∧ z = true ∧ B ≠ 0 ∧ topAll P.nb P.tau B = true) ∨
  (z = false ∧ Bad9 P ((A + B) % (2 ^ P.nb - P.K))) ∨
  (z = true ∧ Bad3 P ((A + (2 ^ P.nb - P.K) - B) % (2 ^ P.nb - P.K))) ∨
  (A = 0 ∧ B = 0) ∨
  (z = false ∧ OddLow P ((A + B) % (2 ^ P.nb - P.K))) ∨
  (z = true ∧ OddLow P ((B + (2 ^ P.nb - P.K) - A) % (2 ^ P.nb - P.K))) ∨
  (z = false ∧ 2 ^ P.nb < B + 2 ^ (P.nb - P.del)) ∨
  (z = true ∧ B + 1 < 2 ^ (P.nb - P.del) ∧ ¬ (fix ≠ 0 ∧ B = 0))

/-- **The swap of zero and the modulus before a step of the division**: when it fires on zero
only, it is exact and sends `B` to `p` exactly when the step asks for it, the flag is set and `B`
is zero. -/
theorem fixLow_div (F : GcdFacts P) {fix : Nat} {z : Bool} {B : Nat} (hB : B < 2 ^ P.nb - P.K)
    (h1 : ¬ (fix ≠ 0 ∧ z = true ∧ B ≠ 0 ∧ topAll P.nb P.tau B = true)) :
    (fix ≠ 0 → ZswapExact P.nb P.tau P.K z B) ∧
      fixLow P.nb P.tau fix P.K z B =
        if fix ≠ 0 ∧ z = true ∧ B = 0 then 2 ^ P.nb - P.K else B := by
  have hz : fix ≠ 0 → ZswapExact P.nb P.tau P.K z B := fun hf hc ↦ by
    rw [Bool.and_eq_true] at hc
    left
    by_contra hB0
    exact h1 ⟨hf, hc.1, hB0, hc.2⟩
  refine ⟨hz, ?_⟩
  rw [fixLow_lt F.K1 (by omega : B < 2 ^ P.nb)]
  by_cases hf : fix = 0
  · rw [ite_eq_left hf, ite_eq_right (fun h ↦ h.1 hf)]
  · rw [ite_eq_right hf, zswapVal_eq (hz hf)]
    by_cases hc : (z && topAll P.nb P.tau B) = true
    · have hc' := hc
      rw [Bool.and_eq_true] at hc'
      have hB0 : B = 0 := by
        by_contra hB0
        exact h1 ⟨hf, hc'.1, hB0, hc'.2⟩
      rw [ite_eq_left hc, ite_eq_left hB0, ite_eq_left ⟨hf, hc'.1, hB0⟩]
    · rw [ite_eq_right hc, ite_eq_right]
      rintro ⟨-, hzt, hB0⟩
      apply hc
      rw [hzt, hB0, topAll_zero]
      rfl

set_option maxHeartbeats 1000000 in
/-- **A step of the division outside `DivBad` is exact and leaves no sign**, on reduced
registers. -/
theorem divStep_ok (F : GcdFacts P) {fix : Nat} {z : Bool} {A B : Nat}
    (hA : A < 2 ^ P.nb - P.K) (hB : B < 2 ^ P.nb - P.K) (h : ¬ DivBad P fix z A B) :
    DivStepExact P.nb P.kap P.tau fix P.K z A B ∧
      wrapOk P.nb P.kap P.del 0 P.K A (xorLow z P.nb (fixLow P.nb P.tau fix P.K z B)) := by
  simp only [DivBad, not_or] at h
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨hz, hB'⟩ := fixLow_div F hB h1
  have kn := F.kn
  have hKk := F.Kk
  have hK1 := F.K1
  have hKN := F.KN
  have hQ := F.Qh
  have hdn : P.del ≤ P.nb := by have := F.kd; omega
  have hQpos : 0 < 2 ^ P.kap := Nat.two_pow_pos _
  unfold DivStepExact
  generalize fixLow P.nb P.tau fix P.K z B = B' at hB' ⊢
  have hfl : B' < 2 ^ P.nb := by rw [hB']; split_ifs <;> omega
  refine ⟨⟨hz, ?_⟩, ?_⟩
  · unfold DivAddExact
    refine ⟨hA, hfl, ?_⟩
    cases z
    · -- without the flag: the sum
      rw [ite_eq_right (fun h ↦ absurd h.2.1 (by simp))] at hB'
      subst B'
      simp only [xorAll, Bool.false_eq_true, ite_false]
      have h2' : ¬ Bad9 P ((A + B) % (2 ^ P.nb - P.K)) := fun hb ↦ h2 ⟨rfl, hb⟩
      have h6' : ¬ OddLow P ((A + B) % (2 ^ P.nb - P.K)) := fun hb ↦ h6 ⟨rfl, hb⟩
      unfold Bad9 at h2'
      unfold OddLow at h6'
      rw [mod_lt_two (by omega : A + B < 2 * (2 ^ P.nb - P.K))] at h2' h6'
      have hov : (A + B) % 2 ^ P.nb % 2 ^ P.kap + (if 2 ^ P.nb ≤ A + B then P.K else 0) <
          2 ^ P.kap := by
        by_cases hc : 2 ^ P.nb ≤ A + B
        · rw [ite_eq_left hc, mod_lt_two (by omega : A + B < 2 * 2 ^ P.nb), ite_eq_right (by omega)]
          rw [ite_eq_right (by omega), show A + B - (2 ^ P.nb - P.K) - P.K = A + B - 2 ^ P.nb by
            omega] at h2'
          omega
        · rw [ite_eq_right hc, Nat.add_zero]; exact Nat.mod_lt _ hQpos
      refine ⟨hov, ?_⟩
      rw [wrapVal_eq (by omega) (by omega) hov]
      by_cases hc : 2 ^ P.nb ≤ A + B
      · rw [ite_eq_left hc, mod_lt_two (by omega : A + B < 2 * 2 ^ P.nb), ite_eq_right (by omega)]
        rw [ite_eq_right (by omega)] at h6'
        rw [show A + B - 2 ^ P.nb + P.K = A + B - (2 ^ P.nb - P.K) by omega]
        exact ⟨by omega, fun ho ↦ by by_contra hl; exact h6' ⟨ho, by omega⟩⟩
      · rw [ite_eq_right hc, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        have hlt : A + B < 2 ^ P.nb - P.K := by
          by_contra hge
          rw [ite_eq_right hge] at h2'
          exact h2' (Or.inl (by omega))
        rw [ite_eq_left hlt] at h6'
        exact ⟨hlt, fun ho ↦ by by_contra hl; exact h6' ⟨ho, by omega⟩⟩
    · -- with the flag: the difference
      have h3' : ¬ Bad3 P ((A + (2 ^ P.nb - P.K) - B) % (2 ^ P.nb - P.K)) :=
        fun hb ↦ h3 ⟨rfl, hb⟩
      have h7' : ¬ OddLow P ((B + (2 ^ P.nb - P.K) - A) % (2 ^ P.nb - P.K)) :=
        fun hb ↦ h7 ⟨rfl, hb⟩
      unfold Bad3 at h3'
      unfold OddLow at h7'
      rw [mod_lt_two (by omega : A + (2 ^ P.nb - P.K) - B < 2 * (2 ^ P.nb - P.K))] at h3'
      rw [mod_lt_two (by omega : B + (2 ^ P.nb - P.K) - A < 2 * (2 ^ P.nb - P.K))] at h7'
      by_cases hc : fix ≠ 0 ∧ B = 0
      · -- the swap sent `B = 0` to `p`: the complement is `K − 1`
        rw [ite_eq_left ⟨hc.1, rfl, hc.2⟩] at hB'
        subst B'
        have hA0 : A ≠ 0 := fun hA0 ↦ h5 ⟨hA0, hc.2⟩
        rw [xorAll_true_val (by omega), show 2 ^ P.nb - 1 - (2 ^ P.nb - P.K) = P.K - 1 by omega]
        have hov : (A + (P.K - 1)) % 2 ^ P.nb % 2 ^ P.kap +
            (if 2 ^ P.nb ≤ A + (P.K - 1) then P.K else 0) < 2 ^ P.kap := by
          rw [ite_eq_right (by omega), Nat.add_zero]; exact Nat.mod_lt _ hQpos
        refine ⟨hov, ?_⟩
        rw [wrapVal_eq (by omega) (by omega) hov, ite_eq_right (by omega), Nat.add_zero,
          Nat.mod_eq_of_lt (by omega), xorAll_true_val (by omega)]
        rw [hc.2, Nat.zero_add, ite_eq_left (by omega)] at h7'
        rw [show 2 ^ P.nb - 1 - (A + (P.K - 1)) = 2 ^ P.nb - P.K - A by omega]
        exact ⟨by omega, fun ho ↦ by by_contra hl; exact h7' ⟨ho, by omega⟩⟩
      · rw [ite_eq_right (fun h ↦ hc ⟨h.1, h.2.2⟩)] at hB'
        subst B'
        rw [xorAll_true_val (by omega)]
        by_cases hab : B < A
        · -- the sum carries: `A − B − 1`, then `K`
          have hov : (A + (2 ^ P.nb - 1 - B)) % 2 ^ P.nb % 2 ^ P.kap +
              (if 2 ^ P.nb ≤ A + (2 ^ P.nb - 1 - B) then P.K else 0) < 2 ^ P.kap := by
            rw [ite_eq_left (by omega),
              mod_lt_two (by omega : A + (2 ^ P.nb - 1 - B) < 2 * 2 ^ P.nb), ite_eq_right (by omega),
              show A + (2 ^ P.nb - 1 - B) - 2 ^ P.nb = A - B - 1 by omega]
            rw [ite_eq_right (by omega), show A + (2 ^ P.nb - P.K) - B - (2 ^ P.nb - P.K) - 1 =
              A - B - 1 by omega] at h3'
            omega
          refine ⟨hov, ?_⟩
          rw [wrapVal_eq (by omega) (by omega) hov, ite_eq_left (by omega),
            mod_lt_two (by omega : A + (2 ^ P.nb - 1 - B) < 2 * 2 ^ P.nb),
            ite_eq_right (by omega), xorAll_true_val (by omega)]
          rw [ite_eq_left (by omega)] at h7'
          rw [show 2 ^ P.nb - 1 - (A + (2 ^ P.nb - 1 - B) - 2 ^ P.nb + P.K) =
            B + (2 ^ P.nb - P.K) - A by omega]
          exact ⟨by omega, fun ho ↦ by by_contra hl; exact h7' ⟨ho, by omega⟩⟩
        · -- no carry: `B − A`
          have hov : (A + (2 ^ P.nb - 1 - B)) % 2 ^ P.nb % 2 ^ P.kap +
              (if 2 ^ P.nb ≤ A + (2 ^ P.nb - 1 - B) then P.K else 0) < 2 ^ P.kap := by
            rw [ite_eq_right (by omega), Nat.add_zero]; exact Nat.mod_lt _ hQpos
          refine ⟨hov, ?_⟩
          rw [wrapVal_eq (by omega) (by omega) hov, ite_eq_right (by omega), Nat.add_zero,
            Nat.mod_eq_of_lt (by omega), xorAll_true_val (by omega)]
          rw [ite_eq_right (by omega)] at h7'
          rw [show 2 ^ P.nb - 1 - (A + (2 ^ P.nb - 1 - B)) =
            B + (2 ^ P.nb - P.K) - A - (2 ^ P.nb - P.K) by omega]
          exact ⟨by omega, fun ho ↦ by by_contra hl; exact h7' ⟨ho, by omega⟩⟩
  · -- the phase comparison: its addend is `h` below the top
    rw [xorLow_lt z hfl]
    refine wrapOk_of_small (t := 0) (w := P.nb) hdn (by have := F.kd; omega) ?_
    rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt (xorAll_lt z hfl)]
    cases z
    · rw [ite_eq_right (fun h ↦ absurd h.2.1 (by simp))] at hB'
      subst B'
      simp only [xorAll, Bool.false_eq_true, ite_false]
      by_contra hc
      exact h8 ⟨rfl, by omega⟩
    · rw [xorAll_true_val hfl]
      by_cases hc : fix ≠ 0 ∧ B = 0
      · rw [ite_eq_left ⟨hc.1, rfl, hc.2⟩] at hB'
        subst B'
        omega
      · rw [ite_eq_right (fun h ↦ hc ⟨h.1, h.2.2⟩)] at hB'
        subst B'
        by_contra hlt
        exact h9 ⟨rfl, by omega, hc⟩

/-! ## A step of the multiplication -/

/-- **The registers on which a step of the multiplication fails**, `D = 2·B` reduced: the
doubling inexact; with the flag the sum `A + D` in `Bad9` (but `p`, which the swap sends to `0`,
when the step asks for it), or in `TopBad` when the step asks for the swap; without it the
difference `A − D` in `Bad3`; the phase comparison's addend (`D` or its complement) within `h` of
the top; both registers zero. -/
def MulBad (P : WinPar) (fix : Nat) (z : Bool) (A B : Nat) : Prop :=
  ¬ DoubleExact P.nb P.kap P.K B ∨
  (z = true ∧ Bad9 P ((A + 2 * B % (2 ^ P.nb - P.K)) % (2 ^ P.nb - P.K)) ∧
    ¬ (fix ≠ 0 ∧ (A + 2 * B % (2 ^ P.nb - P.K)) % (2 ^ P.nb - P.K) = 0)) ∨
  (z = false ∧ Bad3 P ((A + (2 ^ P.nb - P.K) - 2 * B % (2 ^ P.nb - P.K)) % (2 ^ P.nb - P.K))) ∨
  (z = true ∧ fix ≠ 0 ∧ TopBad P ((A + 2 * B % (2 ^ P.nb - P.K)) % (2 ^ P.nb - P.K))) ∨
  (z = true ∧ 2 ^ P.nb < 2 * B % (2 ^ P.nb - P.K) + 2 ^ (P.nb - P.del)) ∨
  (z = false ∧ 2 * B % (2 ^ P.nb - P.K) + 1 < 2 ^ (P.nb - P.del)) ∨
  (A = 0 ∧ B = 0)

/-- **The doubling of a reduced register**, when exact: `2·B` reduced. -/
theorem doubleVal_mod (F : GcdFacts P) {B : Nat} (hB : B < 2 ^ P.nb - P.K)
    (h : DoubleExact P.nb P.kap P.K B) :
    doubleVal P.nb P.kap P.K B = 2 * B % (2 ^ P.nb - P.K) := by
  have hn := F.n1
  have hn1 : 2 ^ P.nb = 2 * 2 ^ (P.nb - 1) := by rw [← pow_succ']; congr 1; omega
  unfold DoubleExact at h
  rw [doubleVal_eq hn F.kn (by omega) (fun h1 ↦ ⟨F.Ko, by rwa [ite_eq_right (by omega)] at h⟩)]
  split_ifs at h ⊢ with hlo
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

set_option maxHeartbeats 1000000 in
/-- **A step of the multiplication outside `MulBad` is exact and leaves no sign**, on reduced
registers. -/
theorem mulStep_ok (F : GcdFacts P) {fix : Nat} {z : Bool} {A B : Nat}
    (hA : A < 2 ^ P.nb - P.K) (hB : B < 2 ^ P.nb - P.K) (h : ¬ MulBad P fix z A B) :
    MulStepExact P.nb P.kap P.tau fix P.K z A B ∧
      wrapOk P.nb P.kap P.del 0 P.K A (xorLow (!z) P.nb (doubleVal P.nb P.kap P.K B)) := by
  simp only [MulBad, not_or, not_not] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hD := doubleVal_mod F hB h1
  have kn := F.kn
  have hKk := F.Kk
  have hK1 := F.K1
  have hKN := F.KN
  have hQ := F.Qh
  have hdn : P.del ≤ P.nb := by have := F.kd; omega
  have hQpos : 0 < 2 ^ P.kap := Nat.two_pow_pos _
  have hpo := F.podd
  have hDp : 2 * B % (2 ^ P.nb - P.K) < 2 ^ P.nb - P.K := Nat.mod_lt _ (by omega)
  have hD0 : 2 * B % (2 ^ P.nb - P.K) = 0 → B = 0 := fun h0 ↦ by
    rw [mod_lt_two (by omega : 2 * B < 2 * (2 ^ P.nb - P.K))] at h0
    split_ifs at h0 <;> omega
  -- the value of a step from the sum
  have hM : mulStepVal P.nb P.kap P.tau fix P.K z A B = fixLow P.nb P.tau fix P.K z
      (xorAll (!z) P.nb (wrapVal P.nb P.kap 0 P.K A (xorAll (!z) P.nb
        (doubleVal P.nb P.kap P.K B)))) := by
    have hDl : doubleVal P.nb P.kap P.K B < 2 ^ P.nb := by rw [hD]; omega
    have hW := wrapVal_lt (w := P.nb) (t := 0) (kap := P.kap) (K := P.K) (X := A)
      (by rw [Nat.zero_add]; exact xorAll_lt (!z) hDl) (by omega)
    rw [Nat.zero_add] at hW
    unfold mulStepVal
    rw [xorLow_lt (!z) hDl, addLow_lt (xorAll_lt (!z) hDl), Nat.mod_eq_of_lt hW,
      xorLow_lt (!z) hW]
  unfold MulStepExact
  rw [hM, hD]
  rw [hD] at hM
  generalize hDd : 2 * B % (2 ^ P.nb - P.K) = D at h2 h3 h4 h5 h6 hDp hD0 hM ⊢
  refine ⟨⟨hA, hB, h1, ?_⟩, ?_⟩
  · cases z
    · -- without the flag: the difference `A − D`
      simp only [Bool.not_false]
      rw [xorAll_true_val (by omega)]
      have h3' : ¬ Bad3 P ((A + (2 ^ P.nb - P.K) - D) % (2 ^ P.nb - P.K)) :=
        fun hb ↦ h3 ⟨rfl, hb⟩
      unfold Bad3 at h3'
      rw [mod_lt_two (by omega : A + (2 ^ P.nb - P.K) - D < 2 * (2 ^ P.nb - P.K))] at h3'
      by_cases had : D < A
      · have hov : (A + (2 ^ P.nb - 1 - D)) % 2 ^ P.nb % 2 ^ P.kap +
            (if 2 ^ P.nb ≤ A + (2 ^ P.nb - 1 - D) then P.K else 0) < 2 ^ P.kap := by
          rw [ite_eq_left (by omega),
            mod_lt_two (by omega : A + (2 ^ P.nb - 1 - D) < 2 * 2 ^ P.nb), ite_eq_right (by omega),
            show A + (2 ^ P.nb - 1 - D) - 2 ^ P.nb = A - D - 1 by omega]
          rw [ite_eq_right (by omega), show A + (2 ^ P.nb - P.K) - D - (2 ^ P.nb - P.K) - 1 =
            A - D - 1 by omega] at h3'
          omega
        refine ⟨hov, fun _ hc ↦ absurd hc (by simp), ?_⟩
        rw [wrapVal_eq (by omega) (by omega) hov, ite_eq_left (by omega),
          mod_lt_two (by omega : A + (2 ^ P.nb - 1 - D) < 2 * 2 ^ P.nb),
          ite_eq_right (by omega), xorAll_true_val (by omega), fixLow_lt hK1 (by omega)]
        split_ifs
        · omega
        · unfold zswapVal; simp only [Bool.false_and, Bool.false_eq_true, ite_false,
            Nat.xor_zero]; omega
      · have hov : (A + (2 ^ P.nb - 1 - D)) % 2 ^ P.nb % 2 ^ P.kap +
            (if 2 ^ P.nb ≤ A + (2 ^ P.nb - 1 - D) then P.K else 0) < 2 ^ P.kap := by
          rw [ite_eq_right (by omega), Nat.add_zero]; exact Nat.mod_lt _ hQpos
        refine ⟨hov, fun _ hc ↦ absurd hc (by simp), ?_⟩
        rw [wrapVal_eq (by omega) (by omega) hov, ite_eq_right (by omega), Nat.add_zero,
          Nat.mod_eq_of_lt (by omega), xorAll_true_val (by omega), fixLow_lt hK1 (by omega)]
        split_ifs
        · omega
        · unfold zswapVal; simp only [Bool.false_and, Bool.false_eq_true, ite_false,
            Nat.xor_zero]; omega
    · -- with the flag: the sum `A + D`
      simp only [Bool.not_true]
      simp only [xorAll, Bool.false_eq_true, ite_false]
      have h2' : ¬ (Bad9 P ((A + D) % (2 ^ P.nb - P.K)) ∧
          ¬ (fix ≠ 0 ∧ (A + D) % (2 ^ P.nb - P.K) = 0)) := fun hb ↦ h2 ⟨rfl, hb⟩
      have h4' : fix ≠ 0 → ¬ TopBad P ((A + D) % (2 ^ P.nb - P.K)) :=
        fun hf hb ↦ h4 ⟨rfl, hf, hb⟩
      unfold Bad9 at h2'
      unfold TopBad at h4'
      rw [mod_lt_two (by omega : A + D < 2 * (2 ^ P.nb - P.K))] at h2' h4'
      have hov : (A + D) % 2 ^ P.nb % 2 ^ P.kap + (if 2 ^ P.nb ≤ A + D then P.K else 0) <
          2 ^ P.kap := by
        by_cases hc : 2 ^ P.nb ≤ A + D
        · rw [ite_eq_left hc, mod_lt_two (by omega : A + D < 2 * 2 ^ P.nb), ite_eq_right (by omega)]
          rw [ite_eq_right (by omega), show A + D - (2 ^ P.nb - P.K) - P.K = A + D - 2 ^ P.nb by
            omega] at h2'
          by_contra hl
          exact h2' ⟨Or.inr ⟨by omega, by omega⟩, fun h ↦ by omega⟩
        · rw [ite_eq_right hc, Nat.add_zero]; exact Nat.mod_lt _ hQpos
      rw [wrapVal_eq (by omega) (by omega) hov]
      refine ⟨hov, ?_, ?_⟩
      · -- the swap fires on `0` and `p` only
        intro hf hc
        rw [Bool.and_eq_true] at hc
        have h4'' := h4' hf
        by_cases hc1 : 2 ^ P.nb ≤ A + D
        · rw [ite_eq_left hc1, mod_lt_two (by omega : A + D < 2 * 2 ^ P.nb), ite_eq_right (by omega)]
            at hc ⊢
          rw [ite_eq_right (by omega)] at h4''
          rw [show A + D - 2 ^ P.nb + P.K = A + D - (2 ^ P.nb - P.K) by omega] at hc
          exact absurd (Or.inl ⟨by omega, hc.2⟩) h4''
        · rw [ite_eq_right hc1, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hc ⊢
          by_cases hp : A + D < 2 ^ P.nb - P.K
          · rw [ite_eq_left hp] at h4''
            left
            by_contra h0
            exact h4'' (Or.inl ⟨h0, hc.2⟩)
          · rw [ite_eq_right hp] at h4''
            right
            by_contra hne
            exact h4'' (Or.inr ⟨by omega, by omega⟩)
      · -- the value is reduced
        rw [fixLow_lt hK1 (by
          split_ifs
          · rw [mod_lt_two (by omega : A + D < 2 * 2 ^ P.nb)]; split_ifs <;> omega
          · rw [Nat.add_zero]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
        by_cases hc1 : 2 ^ P.nb ≤ A + D
        · rw [ite_eq_left hc1, mod_lt_two (by omega : A + D < 2 * 2 ^ P.nb), 
            ite_eq_right (show ¬ (A + D < 2 ^ P.nb) by omega)]
          rw [ite_eq_right (by omega)] at h4'
          rw [show A + D - 2 ^ P.nb + P.K = A + D - (2 ^ P.nb - P.K) by omega]
          split_ifs with hf
          · omega
          · have ht : topAll P.nb P.tau (A + D - (2 ^ P.nb - P.K)) = false := by
              by_contra ht
              exact h4' hf (Or.inl ⟨by omega, by simpa using! ht⟩)
            unfold zswapVal
            rw [ht, Bool.and_false, ite_eq_right (by simp), Nat.xor_zero]
            omega
        · rw [ite_eq_right hc1, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          by_cases hp : A + D < 2 ^ P.nb - P.K
          · rw [ite_eq_left hp] at h2' h4'
            split_ifs with hf
            · exact hp
            · have ht : topAll P.nb P.tau (A + D) = false := by
                by_contra ht
                by_cases h0 : A + D = 0
                · exact h7 ⟨by omega, hD0 (by omega)⟩
                · exact h4' hf (Or.inl ⟨h0, by simpa using! ht⟩)
              unfold zswapVal
              rw [ht, Bool.and_false, ite_eq_right (by simp), Nat.xor_zero]
              exact hp
          · rw [ite_eq_right hp] at h2' h4'
            split_ifs with hf
            · exact absurd ⟨Or.inl (by omega), fun h ↦ h.1 hf⟩ h2'
            · have hs0 : A + D = 2 ^ P.nb - P.K := by
                by_contra hne
                exact h4' hf (Or.inr ⟨by omega, by omega⟩)
              rw [hs0, zswapVal_eq (fun _ ↦ Or.inr rfl), F.top, Bool.and_true, ite_eq_left rfl,
                ite_eq_right (by omega)]
              omega
  · -- the phase comparison: its addend is `h` below the top
    have hDl : D < 2 ^ P.nb := by omega
    rw [xorLow_lt (!z) hDl]
    refine wrapOk_of_small (t := 0) (w := P.nb) hdn (by have := F.kd; omega) ?_
    rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt (xorAll_lt (!z) hDl)]
    cases z
    · simp only [Bool.not_false]
      rw [xorAll_true_val hDl]
      by_contra hc
      exact h6 ⟨rfl, by omega⟩
    · simp only [Bool.not_true, xorAll, Bool.false_eq_true, ite_false]
      by_contra hc
      exact h5 ⟨rfl, by omega⟩

#verify_clean divStep_ok
#verify_clean mulStep_ok

end FormalRV.Audit.IonQ.Failure
