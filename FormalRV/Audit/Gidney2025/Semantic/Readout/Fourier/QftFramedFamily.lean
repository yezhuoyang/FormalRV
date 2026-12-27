import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftFramedLabels

/-!
# Canonical families of the framed `gQftMeasure` readout

This module defines the canonical families of the framed `gQftMeasure` readout. After `u` stages the record
branch `M` is `Σ z Σ s Σ x Σ k [s ≡ M mod 2^u] α(z + 2^dim s) amp_s(u, x, k) |labZ_M z u u x k⟩`: the
readout word `s` sets the amplitude, the branch key `M` sets the label. Two vector identities move the
family: the gradient reindexing after a trip (`reindex_core`), and the combination of the two top data
values at a stage (`hcomb_core`), which is `√2 · amp` when the reading is the next bit of `s` and cancels
otherwise.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.QftMeasureFramed

open scoped BigOperators
open Matrix FormalRV.Framework
open HoareQftMeasureState (Inst Geo lab dataW kickWord a bitN ω P P_split lab_data_lo
  testBit_low_top testBit_top)
open HoareQftMeasureSteps (amp preAmp nrm amp_split amp_succ shift_sum)
open HoareQftStageContract (sqrt_two_ne_zero)
open QftStageFramed (om om_zero om_one_zero om_one_one)

/-! ### The readout word as a parameter -/

/-- the instance at readout word `r` -/
def Qr (Q : Inst) (r : Nat) : Inst := { Q with r := r }

theorem geo_r (Q : Inst) (G : Geo Q) (r : Nat) (hr : r < 2 ^ Q.w) : Geo (Qr Q r) :=
  ⟨G.w_pos, G.g2, G.grad_sep, G.base_cb, G.cb_dim, hr⟩

/-- `lab` after `u` stages reads the readout word only below `u` -/
theorem lab_r_congr (Q : Inst) (r1 r2 u x k : Nat) (hu : u ≤ Q.w)
    (h : ∀ j, j < u → r1.testBit j = r2.testBit j) :
    lab (Qr Q r1) u u x k = lab (Qr Q r2) u u x k := by
  funext i
  unfold lab Qr
  dsimp only
  split_ifs <;> first | rfl | exact h _ (by omega)

theorem labZ_r_congr (Q : Inst) (r1 r2 z u x k : Nat) (hu : u ≤ Q.w)
    (h : ∀ j, j < u → r1.testBit j = r2.testBit j) :
    labZ (Qr Q r1) z u u x k = labZ (Qr Q r2) z u u x k := by
  unfold labZ
  rw [lab_r_congr Q r1 r2 u x k hu h]
  rfl

theorem testBit_mod_low (s u j : Nat) (hj : j < u) : (s % 2 ^ u).testBit j = s.testBit j := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

theorem testBit_key_low (m u k' j : Nat) (hm : m < 2 ^ u) (hj : j < u) :
    (m + 2 ^ u * k').testBit j = m.testBit j := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hm, ite_eq_left hj]

theorem testBit_key_top (m u k' : Nat) (hm : m < 2 ^ u) :
    (m + 2 ^ u * k').testBit u = k'.testBit 0 := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hm, ite_eq_right (lt_irrefl u), Nat.sub_self]

/-- the next bit of a word, as its residue modulo the next power -/
theorem mod_succ (s u : Nat) :
    s % 2 ^ (u + 1) = s % 2 ^ u + 2 ^ u * (if s.testBit u then 1 else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h2 : s / 2 ^ u % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : s / 2 ^ u % 2 = 0 ∨ s / 2 ^ u % 2 = 1) with h | h <;> simp [h]

theorem kickWord_congr (Q : Inst) (s m u x : Nat) (hsm : s % 2 ^ u = m) :
    kickWord (Qr Q m) u x = kickWord (Qr Q s) u x := by
  unfold kickWord a
  congr 1
  refine Finset.sum_congr rfl (fun d hd ↦ ?_)
  rw [Finset.mem_range] at hd
  split_ifs with h0
  · rfl
  · unfold bitN Qr
    dsimp only
    rw [← hsm, testBit_mod_low _ _ _ (by omega)]

/-! ### The families -/

abbrev Idx := Nat × Nat × Nat × Nat

/-- the index set after `u` stages: spectator, readout word, unmeasured data, gradient -/
def SS (Q : Inst) (u : Nat) : Finset Idx :=
  Finset.range (2 ^ Q.dim) ×ˢ Finset.range (2 ^ Q.w) ×ˢ Finset.range (2 ^ (Q.w - u)) ×ˢ
    Finset.range (2 ^ Q.g)

/-- the amplitude of branch `M` after `u` stages -/
noncomputable def camp (Q : Inst) (α : Nat → ℂ) (u M : Nat) (i : Idx) : ℂ :=
  if i.2.1 % 2 ^ u = M then α (i.1 + 2 ^ Q.dim * i.2.1) * amp (Qr Q i.2.1) u i.2.2.1 i.2.2.2
  else 0

/-- the amplitude of branch `M` after trip `u`, before its stage -/
noncomputable def pamp (Q : Inst) (α : Nat → ℂ) (u M : Nat) (i : Idx) : ℂ :=
  if i.2.1 % 2 ^ u = M then
    α (i.1 + 2 ^ Q.dim * i.2.1) * preAmp (Qr Q i.2.1) u i.2.2.1 i.2.2.2
  else 0

/-- the label of branch `M` after `u` stages -/
def clab (Q : Inst) (u M : Nat) (i : Idx) : Nat → Bool := labZ (Qr Q M) i.1 u u i.2.2.1 i.2.2.2

theorem sum_SS {M : Type} [AddCommMonoid M] (Q : Inst) (u : Nat) (F : Idx → M) :
    ∑ i ∈ SS Q u, F i = ∑ z ∈ Finset.range (2 ^ Q.dim), ∑ s ∈ Finset.range (2 ^ Q.w),
      ∑ x ∈ Finset.range (2 ^ (Q.w - u)), ∑ k ∈ Finset.range (2 ^ Q.g), F (z, s, x, k) := by
  simp only [SS, Finset.sum_product]

/-! ### The gradient reindexing after a trip -/

theorem reindex_core (Q : Inst) (u m s x z : Nat) (A : ℂ) :
    ∑ k ∈ Finset.range (2 ^ Q.g), (if s % 2 ^ u = m then A * amp (Qr Q s) u x k else 0) •
        f_to_vec Q.dim (labZ (Qr Q m) z u u x ((kickWord (Qr Q m) u x + k) % 2 ^ Q.g)) =
      ∑ k ∈ Finset.range (2 ^ Q.g), (if s % 2 ^ u = m then A * preAmp (Qr Q s) u x k else 0) •
        f_to_vec Q.dim (labZ (Qr Q m) z u u x k) := by
  by_cases hsm : s % 2 ^ u = m
  · simp only [ite_eq_left hsm]
    rw [kickWord_congr Q s m u x hsm]
    have e := shift_sum (Qr Q s) (-(P (Qr Q s) u x : ℤ)) (kickWord (Qr Q s) u x)
      (A * nrm (Qr Q s) u) (fun k ↦ f_to_vec Q.dim (labZ (Qr Q m) z u u x k))
    simp only at e
    have hl : ∀ k : Nat, A * amp (Qr Q s) u x k =
        ω (Qr Q s) (-(P (Qr Q s) u x : ℤ) - k) * (A * nrm (Qr Q s) u) := by
      intro k; unfold amp; ring
    have hr : ∀ k : Nat, A * preAmp (Qr Q s) u x k =
        ω (Qr Q s) (kickWord (Qr Q s) u x) * ω (Qr Q s) (-(P (Qr Q s) u x : ℤ) - k) *
          (A * nrm (Qr Q s) u) := by
      intro k; unfold preAmp amp; ring
    simp only [hl, hr]
    exact e
  · simp only [ite_eq_right hsm, zero_smul]

/-! ### The combination at a stage -/

theorem bit_labZ (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (m z x k : Nat)
    (hm : m < 2 ^ Q.w) (hx : x < 2 ^ (Q.w - 1 - u)) (hi : Bool) :
    bit (labZ (Qr Q m) z u u ((if hi then 2 ^ (Q.w - 1 - u) else 0) + x) k) (dataW Q u) =
      if hi then 1 else 0 := by
  have hN : Named (Qr Q m) (dataW Q u) := by
    right; left; unfold dataW Qr; dsimp only; omega
  unfold bit
  rw [labZ_named _ _ _ _ _ _ _ hN]
  have e : dataW Q u = (Qr Q m).base + (Q.w - 1 - u) := rfl
  rw [e, lab_data_lo (Qr Q m) (geo_r Q G m hm) _ _ _ _ _ (by unfold Qr; dsimp only; omega)]
  cases hi
  · simp [testBit_low_top _ _ hx]
  · simp [testBit_top _ _ hx]

theorem sq2_comb (c : ℂ) :
    c * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) + c * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) =
      ((Real.sqrt 2 : ℝ) : ℂ) * c := by
  have h2 := sqrt2_mul_sqrt2
  have hne := sqrt_two_ne_zero
  calc c * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) + c * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) =
        c * (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
    _ = c * ((((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by rw [h2]
    _ = ((Real.sqrt 2 : ℝ) : ℂ) * c := by
        rw [mul_assoc (((Real.sqrt 2 : ℝ) : ℂ)), mul_inv_cancel₀ hne, mul_one, mul_comm]

/-- the two stage amplitudes of a pair of top data values -/
theorem scal (c : ℂ) (b : Bool) (k' : Nat) (hk : k' < 2) :
    c * (om k' 0 / ((Real.sqrt 2 : ℝ) : ℂ)) +
        ((if b then (-1 : ℂ) else 1) * c) * (om k' 1 / ((Real.sqrt 2 : ℝ) : ℂ)) =
      if (if b then 1 else 0) = k' then ((Real.sqrt 2 : ℝ) : ℂ) * c else 0 := by
  interval_cases k' <;> cases b <;>
    simp only [om_zero, om_one_zero, om_one_one, Bool.false_eq_true, ite_false, ite_true,
      one_mul, neg_mul, one_ne_zero, zero_ne_one] <;>
    first | ring1 | (rw [← sq2_comb c]; try ring1)

theorem key_eq_iff (m u B k' : Nat) : m + 2 ^ u * B = m + 2 ^ u * k' ↔ B = k' := by
  constructor
  · intro h
    have h1 : 2 ^ u * B = 2 ^ u * k' := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos u) h1
  · rintro rfl; rfl

/-- The combination at stage `u` of one spectator and readout word. -/
theorem hcomb_core (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (s : Nat)
    (hs : s < 2 ^ Q.w) (m k' : Nat) (hm : m < 2 ^ u) (hk' : k' < 2) (z : Nat) (A : ℂ) :
    ∑ x ∈ Finset.range (2 ^ (Q.w - u)), ∑ k ∈ Finset.range (2 ^ Q.g),
        ((if s % 2 ^ u = m then A * preAmp (Qr Q s) u x k else 0) *
          sφ (dataW Q u) k' (labZ (Qr Q m) z u u x k)) •
        f_to_vec Q.dim (sπ (dataW Q u) (Q.cb + u) k' (labZ (Qr Q m) z u u x k)) =
      ∑ x ∈ Finset.range (2 ^ (Q.w - (u + 1))), ∑ k ∈ Finset.range (2 ^ Q.g),
        (if s % 2 ^ (u + 1) = m + 2 ^ u * k' then A * amp (Qr Q s) (u + 1) x k else 0) •
        f_to_vec Q.dim (labZ (Qr Q (m + 2 ^ u * k')) z (u + 1) (u + 1) x k) := by
  have hpu : 2 ^ u ≤ 2 ^ Q.w := Nat.pow_le_pow_right (by decide) hu.le
  have hmw : m < 2 ^ Q.w := lt_of_lt_of_le hm hpu
  have hM : m + 2 ^ u * k' < 2 ^ Q.w := by
    have : 2 ^ (u + 1) ≤ 2 ^ Q.w := Nat.pow_le_pow_right (by decide) hu
    rw [pow_succ] at this
    have : 2 ^ u * k' ≤ 2 ^ u * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsplit : 2 ^ (Q.w - u) = 2 ^ (Q.w - 1 - u) + 2 ^ (Q.w - 1 - u) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [hsplit, Finset.sum_range_add, ← Finset.sum_add_distrib,
    show Q.w - (u + 1) = Q.w - 1 - u by omega]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [Finset.mem_range] at hx
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hL : ∀ hi : Bool, sπ (dataW Q u) (Q.cb + u) k'
      (labZ (Qr Q m) z u u ((if hi then 2 ^ (Q.w - 1 - u) else 0) + x) k) =
        labZ (Qr Q (m + 2 ^ u * k')) z (u + 1) (u + 1) x k := by
    intro hi
    rw [labZ_r_congr Q m (m + 2 ^ u * k') z u _ k hu.le
      (fun j hj ↦ (testBit_key_low m u k' j hm hj).symm)]
    have e := stage_labZ (Qr Q (m + 2 ^ u * k')) (geo_r Q G _ hM) u hu z x k hx hi
    have hr : (Qr Q (m + 2 ^ u * k')).r.testBit u = k'.testBit 0 := testBit_key_top m u k' hm
    rw [hr] at e
    exact e
  have hL0 := hL false
  have hL1 := hL true
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add] at hL0 hL1
  have hb0 := bit_labZ Q G u hu m z x k hmw hx false
  have hb1 := bit_labZ Q G u hu m z x k hmw hx true
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add] at hb0 hb1
  rw [hL0, hL1, ← add_smul]
  congr 1
  unfold sφ
  rw [hb0, hb1]
  by_cases hsm : s % 2 ^ u = m
  · rw [ite_eq_left hsm, ite_eq_left hsm]
    obtain ⟨h1, h2⟩ := amp_split (Qr Q s) (geo_r Q G s hs) u hu x hx k
    have h2' : preAmp (Qr Q s) u (2 ^ (Q.w - 1 - u) + x) k =
        (if s.testBit u then (-1 : ℂ) else 1) * amp (Qr Q s) u x k := h2
    rw [h1, h2', amp_succ (Qr Q s) u hu x k (P_split (Qr Q s) u hu x hx).1, mod_succ, hsm]
    have e := scal (A * amp (Qr Q s) u x k) (s.testBit u) k' hk'
    have ek := key_eq_iff m u (if s.testBit u then 1 else 0) k'
    by_cases hc : (if s.testBit u then 1 else 0) = k'
    · rw [ite_eq_left (ek.mpr hc)]
      rw [ite_eq_left hc] at e
      linear_combination e
    · rw [ite_eq_right (fun h ↦ hc (ek.mp h))]
      rw [ite_eq_right hc] at e
      linear_combination e
  · rw [ite_eq_right hsm, ite_eq_right hsm]
    have hne : s % 2 ^ (u + 1) ≠ m + 2 ^ u * k' := by
      intro h
      apply hsm
      have h1 : s % 2 ^ (u + 1) % 2 ^ u = s % 2 ^ u :=
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ u))
      have h2 : (m + 2 ^ u * k') % 2 ^ u = m := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
      rw [← h1, h, h2]
    rw [ite_eq_right hne]
    ring

#verify_clean reindex_core
#verify_clean hcomb_core

end FormalRV.Audit.Gidney2025.QftMeasureFramed
