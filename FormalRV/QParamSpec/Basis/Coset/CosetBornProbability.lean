import FormalRV.QParamSpec.Basis.Coset.CosetReadout
import FormalRV.QParamSpec.Basis.Probability.BandFibreProbability

/-!
# Born marginal of an exponent word entangled with two finite cosets

This module computes the actual Born marginal of an exponent word entangled with two physical finite
cosets. `two_coset_band_probability` writes the physical band probabilities as residue and two-index
fibre sums, `uniform_two_index_fibres` sums out both uniform representative indices, and
`uniform_two_coset_band_probability` gives the exponent marginal as the residue fibre probability. Both
representative indices remain in the fibre label. The theorems concern the explicit existing basis
writes; they assume neither a modular output distribution nor purity of a retained classical record
mixture.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisCosetBornProbability

open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetReadout
open FormalRV.QParamSpec.BasisBandFibreProbability
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-- Physical band probabilities of a two-coset coherent family are exactly its residue
and two-index fibre sums. Every physical read/collision hypothesis is proved here. -/
theorem two_coset_band_probability {ι : Type} (activeHigh : Bool)
    (dim bits cm N pBase wBase EW n v : Nat) (bg : Nat → Bool)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW) (hfit : EW + n ≤ dim)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hv : v < 2 ^ n)
    (S : Finset ι) (α : ι → ℂ) (read : ι → Fin (2 ^ n)) (residue : ι → Fin N)
    (first second : ι → Fin (2 ^ cm)) :
    let basis := fun a : ι ↦ writeBits (strideWires EW 1 n) (read a).val
      (writeBits (strideWires wBase 1 bits)
        ((if activeHigh then (residue a).val else 0) + (second a).val * N)
        (writeBits (strideWires pBase 1 bits)
          ((if activeHigh then 0 else (residue a).val) + (first a).val * N) bg))
    bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) v (superOf dim S α basis) =
      ∑ z : Fin N × Fin (2 ^ cm) × Fin (2 ^ cm),
        ((Complex.normSq (∑ a ∈ S.filter (fun a ↦ (read a).val = v),
          (if (residue a, first a, second a) = z then (1 : ℂ) else 0) * α a) : ℝ) : ℂ) := by
  dsimp only
  apply bandReadsProb_eq_finite_fibre_sum dim _ v S α _ (fun a ↦ (read a).val)
    (fun a ↦ (residue a, first a, second a))
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hi
    omega
  · intro a _
    exact write_band_pattern_iff EW n (read a).val v _ (read a).isLt hv
  · intro a _ b _
    simpa only [Prod.mk.injEq, Fin.val_inj] using!
      exponent_active_coset_index_iff activeHigh dim bits cm N pBase wBase EW n
        (residue a).val (residue b).val (first a).val (second a).val
        (first b).val (second b).val (read a).val (read b).val bg hsep hbefore hfit hcap
        (residue a).isLt (residue b).isLt (first a).isLt (second a).isLt
        (first b).isLt (second b).isLt (read a).isLt (read b).isLt

/-- Summing both uniform finite-coset representative indices removes exactly their
normalization. The physical residue fibre, including its complex interference, remains. -/
theorem uniform_two_index_fibres {ι β : Type} [Fintype β] [DecidableEq β]
    (L : Nat) (hL : 0 < L) (S : Finset ι) (α : ι → ℂ) (label : ι → β) :
    (∑ z : β × Fin L × Fin L,
      Complex.normSq (∑ a ∈ S.product (Finset.univ : Finset (Fin L × Fin L)),
        (if (label a.1, a.2.1, a.2.2) = z then (1 : ℂ) else 0) * (α a.1 / L))) =
      ∑ z : β, Complex.normSq (∑ a ∈ S, (if label a = z then (1 : ℂ) else 0) * α a) := by
  classical
  have hsum (z : β) (i j : Fin L) :
      (∑ a ∈ S.product (Finset.univ : Finset (Fin L × Fin L)),
        (if (label a.1, a.2.1, a.2.2) = (z, i, j) then (1 : ℂ) else 0) *
          (α a.1 / L)) =
        (∑ a ∈ S, (if label a = z then (1 : ℂ) else 0) * α a) / L := by
    simp only [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Fintype.sum_prod_type, Prod.mk.injEq]
    by_cases ha : label a = z
    · simp [ha, ite_and]
    · simp [ha]
  simp_rw [Fintype.sum_prod_type, hsum, Complex.normSq_div,
    Complex.normSq_natCast]
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  apply Finset.sum_congr rfl
  intro z _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The exponent marginal of two uniformly populated physical cosets is their residue
fibre probability. Both coset sums and their normalization are discharged explicitly. -/
theorem uniform_two_coset_band_probability {ι : Type} (activeHigh : Bool)
    (dim bits cm N pBase wBase EW n v : Nat) (bg : Nat → Bool)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW) (hfit : EW + n ≤ dim)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hv : v < 2 ^ n)
    (S : Finset ι) (α : ι → ℂ) (read : ι → Fin (2 ^ n)) (residue : ι → Fin N) :
    let basis := fun a : ι × Fin (2 ^ cm) × Fin (2 ^ cm) ↦
      writeBits (strideWires EW 1 n) (read a.1).val
        (writeBits (strideWires wBase 1 bits)
          ((if activeHigh then (residue a.1).val else 0) + a.2.2.val * N)
          (writeBits (strideWires pBase 1 bits)
            ((if activeHigh then 0 else (residue a.1).val) + a.2.1.val * N) bg))
    bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) v
        (superOf dim (S.product Finset.univ) (fun a ↦ α a.1 / (2 ^ cm : Nat)) basis) =
      ∑ z : Fin N, ((Complex.normSq (∑ a ∈ S.filter (fun a ↦ (read a).val = v),
        (if residue a = z then (1 : ℂ) else 0) * α a) : ℝ) : ℂ) := by
  classical
  dsimp only
  rw [two_coset_band_probability (ι := ι × Fin (2 ^ cm) × Fin (2 ^ cm))
    activeHigh dim bits cm N pBase wBase EW n v bg
    hsep hbefore hfit hcap hv (S.product Finset.univ) (fun a ↦ α a.1 / (2 ^ cm : Nat))
    (fun a ↦ read a.1) (fun a ↦ residue a.1) (fun a ↦ a.2.1) (fun a ↦ a.2.2)]
  have hf : (S.product (Finset.univ : Finset (Fin (2 ^ cm) × Fin (2 ^ cm)))).filter
      (fun a ↦ (read a.1).val = v) = (S.filter (fun a ↦ (read a).val = v)).product
        (Finset.univ : Finset (Fin (2 ^ cm) × Fin (2 ^ cm))) := by
    ext a
    simp
  rw [hf]
  exact_mod_cast uniform_two_index_fibres (2 ^ cm) (by positivity)
    (S.filter (fun a ↦ (read a).val = v)) α residue

#verify_clean two_coset_band_probability
#verify_clean uniform_two_index_fibres
#verify_clean uniform_two_coset_band_probability

end FormalRV.QParamSpec.BasisCosetBornProbability
