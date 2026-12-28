import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftReadPhaseKernel
import FormalRV.QParamSpec.Basis.Readout.AdaptiveReadout

/-!
# The banded readout is close to the exact Fourier transform (Finding S2, stage 6: theorem T7)

`QftReadPhaseKernel` treats the readout at full precision (`w ≤ g`), where its phase is exactly the
Fourier kernel of the record word. The paper point has `g = 32` gradient bits and data words of
`w = 1152` and `128` bits: stage `u` then adds only the `g - 1` nearest earlier outcomes to the
gradient, and the phase is the Fourier kernel only approximately.

This module writes the parsed phase, for every `g ≥ 1`, as an adaptive kernel in the sense of
`FormalRV.QParamSpec.Basis.AdaptiveReadout`: stage `u` multiplies a set data bit by the sign of
outcome bit `u` and by the phase `stageC Q u p` of the kickback word `a`, which reads the earlier
outcomes `p` only (`ω_P_eq_kern`). The stage phase is `exp(2πi · turn g u p)` with
`turn g u p = Σ_{1 ≤ d < min(g, u+1)} p_{u-d} / 2^(d+1)` (`stageC_eq`); dropping the terms `d ≥ g`
moves it by at most `2π/2^g` (`turn_gap`, `stageC_gap`). With `G ≥ w` gradient bits the kernel is
the exact Fourier kernel (`kern_exact`, from `ω_P_kernel`). Hence, by `kern_dist`:

* `readout_fourier_distLe`: one readout is within `w · 2π/2^g` of the exact Fourier transform, as
  operators on the data word;
* `two_readout_dist`: two readouts in sequence on two data words are within the sum of the two
  bounds of the two exact transforms.

Theorem T7 of docs/design/GIDNEY2025_S2_REPAIR.md itself, the top's branch vector written through
these kernels and the gap of the two masses, is
`Composition/Success/TopReadoutGap.readoutGap_of_top`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareQftMeasureState

open scoped BigOperators
open Finset
open FormalRV.QParamSpec.BasisAdaptiveReadout

/-- the phase of stage `u` after the earlier outcomes `p`: the kickback word of the stage on the
gradient -/
noncomputable def stageC (Q : Inst) (u p : ℕ) : ℂ := ω Q (a { Q with r := p } u : ℤ)

/-- the kickback word of stage `u` reads only the outcomes below `u` -/
theorem a_low (Q : Inst) (u : ℕ) : a { Q with r := Q.r % 2 ^ u } u = a Q u := by
  unfold a
  refine sum_congr rfl fun d hd => ?_
  by_cases h0 : d = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · have hd' := mem_range.mp hd
    have hlt : u - d < u := by omega
    rw [ite_eq_right h0, ite_eq_right h0]
    unfold bitN
    rw [show ({ Q with r := Q.r % 2 ^ u } : Inst).r = Q.r % 2 ^ u from rfl,
      Nat.testBit_mod_two_pow]
    simp [hlt]

theorem ω_half_pos (Q : Inst) (hg : 1 ≤ Q.g) : ω Q ((2 ^ (Q.g - 1) : ℕ) : ℤ) = -1 := by
  have h2 : (2 : ℤ) ^ Q.g = 2 * 2 ^ (Q.g - 1) := by rw [← pow_succ']; congr 1; omega
  have he : ((2 ^ (Q.g - 1) : ℕ) : ℤ) = -((2 ^ (Q.g - 1) : ℕ) : ℤ) + 2 ^ Q.g * 1 := by
    push_cast; rw [h2]; ring
  rw [he, ω_period]
  exact ω_half Q hg

theorem ω_sum (Q : Inst) (f : ℕ → ℕ) :
    ∀ n, ω Q ((∑ i ∈ range n, f i : ℕ) : ℤ) = ∏ i ∈ range n, ω Q (f i : ℤ)
  | 0 => by simp [ω_zero]
  | n + 1 => by rw [sum_range_succ, prod_range_succ, Nat.cast_add, ω_add, ω_sum Q f n]

/-- one stage of the readout phase: the word a set data bit adds is the stage's sign times its
kickback phase -/
theorem ω_bit_term (Q : Inst) (hg : 1 ≤ Q.g) (u j x : ℕ) :
    ω Q ((bitN x j * term Q u : ℕ) : ℤ) = stage (ω Q (a Q u : ℤ)) (Q.r.testBit u)
    (x.testBit j) := by
  have hterm : ω Q ((term Q u : ℕ) : ℤ) = stage (ω Q (a Q u : ℤ)) (Q.r.testBit u) true := by
    unfold term bitN
    cases hr : Q.r.testBit u
    · simp only [Bool.false_eq_true, ite_false, zero_mul, zero_add]
      rfl
    · rw [ite_eq_left rfl, one_mul, Nat.cast_add, ω_add, ω_half_pos Q hg]
      show -1 * ω Q (a Q u : ℤ) = -ω Q (a Q u : ℤ)
      ring
  unfold bitN
  cases hx : x.testBit j
  · simp only [Bool.false_eq_true, ite_false, zero_mul, Nat.cast_zero, ω_zero]
    cases Q.r.testBit u <;> rfl
  · rw [ite_eq_left rfl, one_mul, hterm]

/-- **The readout phase is an adaptive kernel.** For every number of gradient bits `g ≥ 1`,
`ω(qftReadPhase) / √(2^w)` is the kernel `kern` of the stage phases `stageC`, at the record word and
the data word. -/
theorem ω_P_eq_kern (Q : Inst) (hg : 1 ≤ Q.g) (x : ℕ) :
    ω Q (P Q 0 x : ℤ) / (Real.sqrt ((2 : ℝ) ^ Q.w) : ℂ) = kern Q.w (stageC Q) Q.r x := by
  rw [kern_eq_prod, sqrt_two_pow_cast]
  unfold P
  rw [Nat.sub_zero, ω_sum]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.zero_add, ω_bit_term Q hg]
  unfold stageC
  rw [a_low]

/-- the angle of stage `u`, in turns -/
noncomputable def turn (g u p : ℕ) : ℝ :=
  ∑ d ∈ range (min g (u + 1)), if d = 0 then 0 else (bitN p (u - d) : ℝ) / 2 ^ (d + 1)

theorem a_div (Q : Inst) (u : ℕ) : ((a Q u : ℕ) : ℝ) / 2 ^ Q.g = turn Q.g u Q.r := by
  unfold a turn
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' : d < Q.g := by have := mem_range.mp hd; omega
  by_cases h0 : d = 0
  · rw [ite_eq_left h0, ite_eq_left h0, Nat.cast_zero, zero_div]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hp : (2 : ℝ) ^ Q.g = 2 ^ (Q.g - d - 1) * 2 ^ (d + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]
    push_cast
    field_simp

theorem stageC_eq (Q : Inst) (u p : ℕ) :
    stageC Q u p = Complex.exp (Complex.I * ((2 * Real.pi * turn Q.g u p : ℝ) : ℂ)) := by
  have ha := a_div { Q with r := p } u
  have ha' : ((a { Q with r := p } u : ℤ) : ℂ) / (2 : ℂ) ^ Q.g = ((turn Q.g u p : ℝ) : ℂ) := by
    rw [← ha]; push_cast; rfl
  unfold stageC ω
  rw [mul_div_assoc, ha']
  congr 1
  push_cast
  ring

theorem stageC_unit (Q : Inst) (u p : ℕ) : Complex.normSq (stageC Q u p) = 1 := by
  rw [stageC_eq, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]

theorem turn_gap (g G u p : ℕ) (hgG : g ≤ G) :
    0 ≤ turn G u p - turn g u p ∧ turn G u p - turn g u p ≤ (1 / 2 : ℝ) ^ g := by
  have hmn : min g (u + 1) ≤ min G (u + 1) := by omega
  have hsplit := sum_range_add_sum_Ico
    (fun d => if d = 0 then (0 : ℝ) else (bitN p (u - d) : ℝ) / 2 ^ (d + 1)) hmn
  have hdiff : turn G u p - turn g u p =
      ∑ d ∈ Ico (min g (u + 1)) (min G (u + 1)),
        if d = 0 then (0 : ℝ) else (bitN p (u - d) : ℝ) / 2 ^ (d + 1) := by
    unfold turn; linarith
  have hb : ∀ d, (0 : ℝ) ≤ (if d = 0 then (0 : ℝ) else (bitN p (u - d) : ℝ) / 2 ^ (d + 1)) ∧
      (if d = 0 then (0 : ℝ) else (bitN p (u - d) : ℝ) / 2 ^ (d + 1)) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
    intro d
    by_cases h0 : d = 0
    · rw [ite_eq_left h0]; exact ⟨le_refl _, by positivity⟩
    · rw [ite_eq_right h0]
      have hbit : (bitN p (u - d) : ℝ) = 0 ∨ (bitN p (u - d) : ℝ) = 1 := by
        unfold bitN; split_ifs <;> simp
      rcases hbit with h | h <;> rw [h]
      · rw [zero_div]; exact ⟨le_refl _, by positivity⟩
      · exact ⟨by positivity, (one_div_pow (2 : ℝ) (d + 1)).ge⟩
  rw [hdiff]
  refine ⟨sum_nonneg fun d _ => (hb d).1, ?_⟩
  calc ∑ d ∈ Ico (min g (u + 1)) (min G (u + 1)),
          (if d = 0 then (0 : ℝ) else (bitN p (u - d) : ℝ) / 2 ^ (d + 1))
      ≤ ∑ d ∈ Ico (min g (u + 1)) (min G (u + 1)), (1 / 2 : ℝ) ^ (d + 1) :=
        sum_le_sum fun d _ => (hb d).2
    _ ≤ (1 / 2 : ℝ) ^ g := by
        by_cases hgu : u + 1 ≤ g
        · rw [show min g (u + 1) = u + 1 by omega, show min G (u + 1) = u + 1 by omega,
            Ico_self, sum_empty]
          positivity
        · obtain ⟨k, hk⟩ : ∃ k, min G (u + 1) = g + k := ⟨min G (u + 1) - g, by omega⟩
          rw [show min g (u + 1) = g by omega, hk, geom_tail]
          have : (0 : ℝ) ≤ (1 / 2) ^ (g + k) := by positivity
          linarith

/-- a stage phase with `g` gradient bits is within `2π/2^g` of the one with `G ≥ g` -/
theorem stageC_gap (Q : Inst) (G : ℕ) (hgG : Q.g ≤ G) (u p : ℕ) :
    Complex.normSq (stageC Q u p - stageC { Q with g := G } u p) ≤
      (2 * Real.pi / 2 ^ Q.g) ^ 2 := by
  rw [stageC_eq Q, stageC_eq { Q with g := G }]
  refine (normSq_exp_sub_exp_le _ _).trans ?_
  have hgap := turn_gap Q.g G u p hgG
  have hπ := Real.pi_pos
  have he : 2 * Real.pi * turn ({ Q with g := G } : Inst).g u p - 2 * Real.pi * turn Q.g u p =
      2 * Real.pi * (turn G u p - turn Q.g u p) := by
    show 2 * Real.pi * turn G u p - 2 * Real.pi * turn Q.g u p = _
    ring
  rw [he]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) hgap.1) ?_ 2
  rw [div_eq_mul_one_div, ← one_div_pow]
  exact mul_le_mul_of_nonneg_left hgap.2 (by positivity)

/-- **The banded readout is within `w · 2π/2^g` of the readout on `G ≥ g` gradient bits**, as
operators on the data word. -/
theorem readout_distLe (Q : Inst) (G : ℕ) (hgG : Q.g ≤ G) :
    DistLe (kern Q.w (stageC Q)) (kern Q.w (stageC { Q with g := G })) Q.w
      (Q.w * (2 * Real.pi / 2 ^ Q.g)) := by
  have h := kern_dist Q.w (stageC Q) (stageC { Q with g := G }) (fun _ => 2 * Real.pi / 2 ^ Q.g)
    (stageC_unit Q) (stageC_unit _) (fun _ => by positivity) (fun u p => stageC_gap Q G hgG u p)
  rwa [sum_const, card_range, nsmul_eq_mul] at h

/-- with at least as many gradient bits as data bits the readout is the exact Fourier kernel -/
theorem kern_exact (Q : Inst) (G : ℕ) (hG1 : 1 ≤ G) (hG : Q.w ≤ G) :
    kern Q.w (stageC { Q with g := G }) = fourierK Q.w := by
  funext r x
  have h1 : ω { Q with g := G, r := r } (P { Q with g := G, r := r } 0 x : ℤ) /
      (Real.sqrt ((2 : ℝ) ^ Q.w) : ℂ) = kern Q.w (stageC { Q with g := G }) r x :=
    ω_P_eq_kern { Q with g := G, r := r } hG1 x
  rw [← h1, ω_P_kernel { Q with g := G, r := r } x hG]
  rfl

/-- **Theorem T7, one readout.** The program's readout of `w` data bits on `g` gradient bits,
as an operator from the data word to the outcome word, is within `w · 2π/2^g` of the exact Fourier
transform, for every `g ≥ 1` (no `w ≤ g`). -/
theorem readout_fourier_distLe (Q : Inst) :
    DistLe (kern Q.w (stageC Q)) (fourierK Q.w) Q.w (Q.w * (2 * Real.pi / 2 ^ Q.g)) := by
  have h := readout_distLe Q (Q.g + Q.w + 1) (by omega)
  rwa [kern_exact Q (Q.g + Q.w + 1) (by omega) (by omega)] at h

theorem readout_isIso (Q : Inst) : IsIso (kern Q.w (stageC Q)) Q.w :=
  kern_iso Q.w (stageC Q) (stageC_unit Q)

theorem fourier_isIso (Q : Inst) : IsIso (fourierK Q.w) Q.w := by
  rw [← kern_exact Q (Q.w + 1) (by omega) (by omega)]
  exact kern_iso Q.w _ (stageC_unit _)

/-- **Theorem T7, the two readouts in sequence.** On any joint input `ψ` of two data words, the
two program readouts differ from the two exact Fourier transforms by at most
`(wA · 2π/2^gA + wB · 2π/2^gB)` times the norm of `ψ`. -/
theorem two_readout_dist (QA QB : Inst) (ψ : ℕ → ℕ → ℂ) :
    ∑ r1 ∈ range (2 ^ QA.w), ∑ r2 ∈ range (2 ^ QB.w),
        Complex.normSq (∑ x1 ∈ range (2 ^ QA.w), ∑ x2 ∈ range (2 ^ QB.w),
          (kern QA.w (stageC QA) r1 x1 * kern QB.w (stageC QB) r2 x2 -
            fourierK QA.w r1 x1 * fourierK QB.w r2 x2) * ψ x1 x2) ≤
      (QA.w * (2 * Real.pi / 2 ^ QA.g) + QB.w * (2 * Real.pi / 2 ^ QB.g)) ^ 2 *
        ∑ x1 ∈ range (2 ^ QA.w), ∑ x2 ∈ range (2 ^ QB.w), Complex.normSq (ψ x1 x2) :=
  two_register QA.w QB.w _ _ _ _ _ _ (by positivity) (by positivity)
    (fourier_isIso QA) (readout_isIso QB) (readout_fourier_distLe QA) (readout_fourier_distLe QB) ψ

#verify_clean ω_P_eq_kern
#verify_clean stageC_gap
#verify_clean kern_exact
#verify_clean readout_fourier_distLe
#verify_clean two_readout_dist

end FormalRV.Audit.Gidney2025.HoareQftMeasureState
