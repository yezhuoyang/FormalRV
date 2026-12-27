import FormalRV.Shor.EkeraHastad.ModularLabels

/-!
# Fourier algebra for the guarded modular labels

This module proves exact Fourier identities for the guarded modular labels: `phase_eq_phase_bmod`,
`fourier_fibre_normSq_eq_centered` and `modular_fourier_sum_eq_ehProb`, which equates the modular Fourier
sum with `ehProb`. These identities evaluate finite complex amplitude sums; they neither assume a circuit
output distribution nor identify an approximate physical circuit with the ideal modular oracle.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.ModularFourier

open scoped BigOperators
open FormalRV.CFS.EkeraLemma7
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.Shor.EkeraHastad.ModularLabels

private theorem normSq_phase (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp

private theorem normSq_sum_neg_phase {ι : Type*} (s : Finset ι) (θ : ι → ℝ) :
    Complex.normSq (∑ b ∈ s, Complex.exp (((-θ b : ℝ) : ℂ) * Complex.I)) =
      Complex.normSq (∑ b ∈ s, Complex.exp ((θ b : ℂ) * Complex.I)) := by
  have he : (∑ b ∈ s, Complex.exp (((-θ b : ℝ) : ℂ) * Complex.I)) =
      starRingEnd ℂ (∑ b ∈ s, Complex.exp ((θ b : ℂ) * Complex.I)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [he, Complex.normSq_conj]

/-- Integer multiples of a full Fourier period disappear, including balanced reduction. -/
theorem phase_eq_phase_bmod (Q : Nat) (hQ : 0 < Q) (u b : ℤ) :
    Complex.exp ((((2 * Real.pi / (Q : ℝ)) * b * u : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((2 * Real.pi / (Q : ℝ)) * b * Int.bmod u Q : ℝ) : ℂ) * Complex.I) := by
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  have hu : (u : ℝ) = (Int.bmod u Q : ℝ) + (Q : ℝ) * (Int.bdiv u Q : ℝ) := by
    exact_mod_cast (Int.bmod_add_bdiv u Q).symm
  have he : ((((2 * Real.pi / (Q : ℝ)) * b * u : ℝ) : ℂ) * Complex.I) =
      ((((2 * Real.pi / (Q : ℝ)) * b * Int.bmod u Q : ℝ) : ℂ) * Complex.I) +
        ((b * Int.bdiv u Q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hu]
    push_cast
    field_simp [hQC]
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The actual negative Fourier phases on one integer fibre have the centered EH norm.
The discarded factors are common unit phases; balancing removes full integer periods. -/
theorem fourier_fibre_normSq_eq_centered (ℓ m d j k : Nat) (e : ℤ) :
    Complex.normSq (∑ b ∈ ehBe ℓ m d e,
      Complex.exp (((-(2 * Real.pi *
        (((e + (b : ℤ) * d).toNat : ℝ) * j / (2 : ℝ) ^ (ℓ + m) +
          (b : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) * Complex.I)) =
      Complex.normSq (∑ b ∈ ehBe ℓ m d e,
        Complex.exp ((((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) *
          ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) *
            (cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℝ) : ℝ) : ℂ) *
              Complex.I)) := by
  rw [normSq_sum_neg_phase]
  let u : ℤ := (d : ℤ) * j + 2 ^ m * k
  let c : ℤ := cresid u (2 ^ (ℓ + m))
  let σ : ℝ := 2 * Real.pi / (2 : ℝ) ^ (ℓ + m)
  let center : ℝ := (2 : ℝ) ^ (ℓ - 1)
  let common : ℂ := Complex.exp (((σ * ((e : ℝ) * j + center * c) : ℝ) : ℂ) * Complex.I)
  have hpoint : ∀ b ∈ ehBe ℓ m d e,
      Complex.exp (((2 * Real.pi *
        (((e + (b : ℤ) * d).toNat : ℝ) * j / (2 : ℝ) ^ (ℓ + m) +
          (b : ℝ) * k / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) * Complex.I) =
        common * Complex.exp (((σ * ((b : ℝ) - center) * c : ℝ) : ℂ) * Complex.I) := by
    intro b hb
    have hb0 := (Finset.mem_filter.mp hb).2.1
    have hA : ((e + (b : ℤ) * d).toNat : ℝ) = (e : ℝ) + (b : ℝ) * d := by
      exact_mod_cast Int.toNat_of_nonneg hb0
    have hfactor : 2 * Real.pi *
        (((e + (b : ℤ) * d).toNat : ℝ) * j / (2 : ℝ) ^ (ℓ + m) +
          (b : ℝ) * k / (2 : ℝ) ^ ℓ) = σ * (e : ℝ) * j + σ * b * u := by
      rw [hA]
      dsimp [σ, u]
      push_cast
      rw [pow_add]
      field_simp
      ring
    rw [hfactor, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hmod := phase_eq_phase_bmod (2 ^ (ℓ + m)) (by positivity) u (b : ℤ)
    have hmod' : Complex.exp (((σ * b * u : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((σ * b * c : ℝ) : ℂ) * Complex.I) := by
      simpa [σ, c, cresid] using! hmod
    rw [hmod']
    dsimp [common]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : (∑ b ∈ ehBe ℓ m d e, Complex.exp (((2 * Real.pi *
      (((e + (b : ℤ) * d).toNat : ℝ) * j / (2 : ℝ) ^ (ℓ + m) +
        (b : ℝ) * k / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) * Complex.I)) =
      common * ∑ b ∈ ehBe ℓ m d e,
        Complex.exp (((σ * ((b : ℝ) - center) * c : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hpoint
  rw [hsum, Complex.normSq_mul]
  have hcommon : Complex.normSq common = 1 := normSq_phase _
  rw [hcommon, one_mul]

/-- The normalized two-register modular Fourier amplitude sum equals the existing `ehProb`.
This is an exact identity on explicit amplitudes, with no assumed measurement distribution. -/
theorem modular_fourier_sum_eq_ehProb (g N ℓ m d j k : Nat) (hg : g.Coprime N)
    (hN : 1 < N) (hd : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1) :
    let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
    let label := fun ab : Nat × Nat ↦
      ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N)
    let amplitude := fun ab : Nat × Nat ↦
      Complex.exp (((-(2 * Real.pi *
        ((ab.1 : ℝ) * j / (2 : ℝ) ^ (ℓ + m) + (ab.2 : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
          Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)
    (∑ z ∈ pairs.image label,
      Complex.normSq (∑ ab ∈ pairs.filter (fun ab ↦ label ab = z), amplitude ab)) =
      ehProb ℓ m d j k := by
  classical
  dsimp only
  rw [sum_normSq_modular_fibres_eq_ehBe g N ℓ m d hg hN hd hguard]
  dsimp only
  have hden : Complex.normSq ((((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)) =
      (2 : ℝ) ^ (2 * (2 * ℓ + m)) := by
    rw [map_pow]
    have htwo : Complex.normSq ((2 : ℝ) : ℂ) = (2 : ℝ) ^ 2 := by
      norm_num [Complex.normSq_apply]
    rw [htwo, ← pow_mul]
  simp_rw [← Finset.sum_div, Complex.normSq_div]
  simp_rw [hden, fourier_fibre_normSq_eq_centered]
  rw [← Finset.sum_div]
  unfold ehProb
  ring

#verify_clean phase_eq_phase_bmod
#verify_clean fourier_fibre_normSq_eq_centered
#verify_clean modular_fourier_sum_eq_ehProb

end FormalRV.Shor.EkeraHastad.ModularFourier
