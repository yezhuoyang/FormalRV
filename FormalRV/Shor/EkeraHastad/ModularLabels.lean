import FormalRV.Shor.EkeraHastad.FactoringReduction
import FormalRV.Shor.EkeraHastad.EkeraEndToEnd

/-!
# Modular labels and integer fibres describe the same partition

This module proves that the finite modular labels and the integer fibres describe the same partition
under the source's explicit short-period guard: `public_power_eq_factor_sum`, `modular_label_eq_iff`,
`integer_fibre_eq_image_ehBe`, `modular_fibre_eq_image_ehBe`, `sum_modular_fibre_eq_ehBe` and
`sum_normSq_modular_fibres_eq_ehBe`. The weighted identities preserve arbitrary complex amplitudes. They
assume no circuit output distribution and define no quantum semantics.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.ModularLabels

open scoped BigOperators
open FormalRV.Shor.EkeraHastad.FactoringReduction
open FormalRV.CFS.EkeraLemma7

/-- The public second base equals the factor-sum power as an existing modular unit. -/
theorem public_power_eq_factor_sum (g p q : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q)) :
    ZMod.unitOfCoprime g hg ^ (p * q + 1) = ZMod.unitOfCoprime g hg ^ (p + q) := by
  apply Units.ext
  have h := (ZMod.natCast_eq_natCast_iff' (g ^ (p * q + 1)) (g ^ (p + q)) (p * q)).mpr
    (pow_semiprime_add_one_mod g p q hp hq hpq hg)
  simpa using! h

/-- The inverse public second base gives the signed integer exponent used by `ehBe`. -/
theorem public_product_eq_integer_power (g p q A B : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q)) :
    ZMod.unitOfCoprime g hg ^ A * (ZMod.unitOfCoprime g hg ^ (p * q + 1))⁻¹ ^ B =
      ZMod.unitOfCoprime g hg ^ ((A : ℤ) - ((p + q : Nat) : ℤ) * B) := by
  rw [public_power_eq_factor_sum g p q hp hq hpq hg, inv_pow, ← pow_mul]
  rw [show ((p + q : Nat) : ℤ) * B = (( (p + q) * B : Nat) : ℤ) by push_cast; rfl]
  rw [zpow_natCast_sub_natCast, div_eq_mul_inv]

/-- Two points in the exponent rectangle have equal labels exactly in the same integer fibre. -/
theorem modular_label_eq_iff (g N Q L d A B A' B' : Nat)
    (hN : 1 < N) (hg : g.Coprime N)
    (hguard : ∀ t : Nat, t < Q + d * (L - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hA : A < Q) (hB : B < L) (hA' : A' < Q) (hB' : B' < L) :
    ((ZMod.unitOfCoprime g hg ^ ((A : ℤ) - (d : ℤ) * B) : (ZMod N)ˣ) : ZMod N) =
        ((ZMod.unitOfCoprime g hg ^ ((A' : ℤ) - (d : ℤ) * B') : (ZMod N)ˣ) : ZMod N) ↔
      (A : ℤ) - (d : ℤ) * B = (A' : ℤ) - (d : ℤ) * B' := by
  constructor
  · exact modular_zpow_injOn_support g N Q L d hN hg hguard
      (power_product_exponent_mem_support Q L d A B hA hB)
      (power_product_exponent_mem_support Q L d A' B' hA' hB')
  · intro h
    rw [h]

/-- The existing valid-`b` set enumerates each integer fibre once, retaining both coordinates. -/
theorem integer_fibre_eq_image_ehBe (ℓ m d : Nat) (e : ℤ) :
    ((Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))).filter
      (fun ab ↦ (ab.1 : ℤ) - (d : ℤ) * ab.2 = e) =
      (ehBe ℓ m d e).image (fun b : Nat ↦ ((e + (b : ℤ) * d).toNat, b)) := by
  classical
  ext ab
  constructor
  · intro hab
    obtain ⟨hrange, he⟩ := Finset.mem_filter.mp hab
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hrange
    have he' : e + (ab.2 : ℤ) * d = ab.1 := by nlinarith
    refine Finset.mem_image.mpr ⟨ab.2, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩
      · rw [he']
        positivity
      · rw [he']
        exact_mod_cast Finset.mem_range.mp hA
    · simp [he']
  · intro hab
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hab
    obtain ⟨hB, h0, hlt⟩ := Finset.mem_filter.mp hb
    have hc : ((e + (b : ℤ) * d).toNat : ℤ) = e + (b : ℤ) * d :=
      Int.toNat_of_nonneg h0
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hB⟩, ?_⟩
    · apply Finset.mem_range.mpr
      have hAZ : ((e + (b : ℤ) * d).toNat : ℤ) < (2 : ℤ) ^ (ℓ + m) := by rwa [hc]
      exact_mod_cast hAZ
    · dsimp only
      rw [hc]
      ring

/-- The modular fibre at any supported integer label is exactly the established `ehBe` fibre. -/
theorem modular_fibre_eq_image_ehBe (g N ℓ m d : Nat) (hg : g.Coprime N)
    (hN : 1 < N)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (e : ℤ) (he : e ∈ Set.Ico (-((d * (2 ^ ℓ - 1) : Nat) : ℤ)) (2 ^ (ℓ + m) : Nat)) :
    ((Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))).filter
      (fun ab ↦
        ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N) =
          ((ZMod.unitOfCoprime g hg ^ e : (ZMod N)ˣ) : ZMod N)) =
      (ehBe ℓ m d e).image (fun b : Nat ↦ ((e + (b : ℤ) * d).toNat, b)) := by
  classical
  rw [← integer_fibre_eq_image_ehBe]
  apply Finset.filter_congr
  intro ab hab
  obtain ⟨hA, hB⟩ := Finset.mem_product.mp hab
  constructor
  · exact modular_zpow_injOn_support g N (2 ^ (ℓ + m)) (2 ^ ℓ) d hN hg hguard
      (power_product_exponent_mem_support _ _ _ _ _
        (Finset.mem_range.mp hA) (Finset.mem_range.mp hB)) he
  · intro h
    rw [h]

/-- Arbitrary complex amplitudes can be grouped by the actual modular labels using `ehBe`. -/
theorem sum_modular_fibre_eq_ehBe (g N ℓ m d : Nat) (hg : g.Coprime N)
    (hN : 1 < N)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (e : ℤ) (he : e ∈ Set.Ico (-((d * (2 ^ ℓ - 1) : Nat) : ℤ)) (2 ^ (ℓ + m) : Nat))
    (amplitude : Nat × Nat → ℂ) :
    (∑ ab ∈ ((Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))).filter
      (fun ab ↦
        ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N) =
          ((ZMod.unitOfCoprime g hg ^ e : (ZMod N)ˣ) : ZMod N)), amplitude ab) =
      ∑ b ∈ ehBe ℓ m d e, amplitude ((e + (b : ℤ) * d).toNat, b) := by
  classical
  rw [modular_fibre_eq_image_ehBe g N ℓ m d hg hN hguard e he, Finset.sum_image]
  intro a _ b _ hab
  exact congrArg Prod.snd hab

/-- Every exponent from the rectangle is in the integer range already used by `ehProb`. -/
theorem integer_exponent_mem_ehE (ℓ m d A B : Nat) (hd : d < 2 ^ m)
    (hA : A < 2 ^ (ℓ + m)) (hB : B < 2 ^ ℓ) :
    (A : ℤ) - (d : ℤ) * B ∈ ehE ℓ m := by
  have hdB : d * B < 2 ^ (ℓ + m) := by
    calc
      d * B ≤ d * 2 ^ ℓ := Nat.mul_le_mul_left d hB.le
      _ < 2 ^ m * 2 ^ ℓ := Nat.mul_lt_mul_of_pos_right hd (by positivity)
      _ = 2 ^ (ℓ + m) := by rw [← pow_add, Nat.add_comm m ℓ]
  have hdBZ : (d : ℤ) * B < (2 : ℤ) ^ (ℓ + m) := by exact_mod_cast hdB
  have hAZ : (A : ℤ) < (2 : ℤ) ^ (ℓ + m) := by exact_mod_cast hA
  have hnonneg : 0 ≤ (d : ℤ) * B := by positivity
  simp only [ehE, Finset.mem_Ioo]
  constructor <;> omega

/-- A fibre is nonempty precisely when its integer label is produced by the exponent rectangle. -/
theorem ehBe_nonempty_iff_mem_exponent_image (ℓ m d : Nat) (e : ℤ) :
    (ehBe ℓ m d e).Nonempty ↔
      e ∈ ((Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))).image
        (fun ab ↦ (ab.1 : ℤ) - (d : ℤ) * ab.2) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    have hf : ((e + (b : ℤ) * d).toNat, b) ∈
        ((Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))).filter
          (fun ab ↦ (ab.1 : ℤ) - (d : ℤ) * ab.2 = e) := by
      rw [integer_fibre_eq_image_ehBe]
      exact Finset.mem_image_of_mem _ hb
    exact Finset.mem_image.mpr ⟨_, (Finset.mem_filter.mp hf).1,
      (Finset.mem_filter.mp hf).2⟩
  · intro he
    obtain ⟨ab, hab, he⟩ := Finset.mem_image.mp he
    have hf : ab ∈
        ((Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))).filter
          (fun ab ↦ (ab.1 : ℤ) - (d : ℤ) * ab.2 = e) := Finset.mem_filter.mpr ⟨hab, he⟩
    rw [integer_fibre_eq_image_ehBe] at hf
    obtain ⟨b, hb, _⟩ := Finset.mem_image.mp hf
    exact ⟨b, hb⟩

/-- Tracing the modular labels gives exactly the integer-fibre squared-amplitude sum.
The amplitudes are arbitrary, so this identity applies to the actual Fourier coefficients. -/
theorem sum_normSq_modular_fibres_eq_ehBe (g N ℓ m d : Nat) (hg : g.Coprime N)
    (hN : 1 < N) (hd : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (amplitude : Nat × Nat → ℂ) :
    let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
    let label := fun ab : Nat × Nat ↦
      ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N)
    (∑ z ∈ pairs.image label,
      Complex.normSq (∑ ab ∈ pairs.filter (fun ab ↦ label ab = z), amplitude ab)) =
      ∑ e ∈ ehE ℓ m, Complex.normSq
        (∑ b ∈ ehBe ℓ m d e, amplitude ((e + (b : ℤ) * d).toNat, b)) := by
  classical
  let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
  let exponent := fun ab : Nat × Nat ↦ (ab.1 : ℤ) - (d : ℤ) * ab.2
  let unitLabel := fun e : ℤ ↦ ((ZMod.unitOfCoprime g hg ^ e : (ZMod N)ˣ) : ZMod N)
  change (∑ z ∈ pairs.image (fun ab ↦ unitLabel (exponent ab)),
    Complex.normSq (∑ ab ∈ pairs.filter (fun ab ↦ unitLabel (exponent ab) = z),
      amplitude ab)) = _
  have hsupport : ∀ e ∈ pairs.image exponent,
      e ∈ Set.Ico (-((d * (2 ^ ℓ - 1) : Nat) : ℤ)) (2 ^ (ℓ + m) : Nat) := by
    intro e he
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hab
    exact power_product_exponent_mem_support _ _ _ _ _
      (Finset.mem_range.mp hA) (Finset.mem_range.mp hB)
  have hE : pairs.image exponent ⊆ ehE ℓ m := by
    intro e he
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hab
    exact integer_exponent_mem_ehE ℓ m d _ _ hd
      (Finset.mem_range.mp hA) (Finset.mem_range.mp hB)
  have himage : pairs.image (fun ab ↦ unitLabel (exponent ab)) =
      (pairs.image exponent).image unitLabel := by
    simp only [Finset.image_image, Function.comp_def]
  rw [himage, Finset.sum_image]
  · calc
      _ = ∑ e ∈ pairs.image exponent, Complex.normSq
          (∑ b ∈ ehBe ℓ m d e, amplitude ((e + (b : ℤ) * d).toNat, b)) := by
        apply Finset.sum_congr rfl
        intro e he
        congr 1
        exact sum_modular_fibre_eq_ehBe g N ℓ m d hg hN hguard e (hsupport e he) amplitude
      _ = _ := by
        apply Finset.sum_subset hE
        intro e _ hnot
        have hb : ehBe ℓ m d e = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          intro he
          exact hnot ((ehBe_nonempty_iff_mem_exponent_image ℓ m d e).mp he)
        simp [hb]
  · intro e he f hf hef
    exact modular_zpow_injOn_support g N _ _ d hN hg hguard
      (hsupport e he) (hsupport f hf) hef

#verify_clean public_power_eq_factor_sum
#verify_clean public_product_eq_integer_power
#verify_clean modular_label_eq_iff
#verify_clean integer_fibre_eq_image_ehBe
#verify_clean modular_fibre_eq_image_ehBe
#verify_clean sum_modular_fibre_eq_ehBe
#verify_clean integer_exponent_mem_ehE
#verify_clean ehBe_nonempty_iff_mem_exponent_image
#verify_clean sum_normSq_modular_fibres_eq_ehBe

end FormalRV.Shor.EkeraHastad.ModularLabels
