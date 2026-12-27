import FormalRV.QParamSpec.Basis.Readout.FourierReadout
import FormalRV.QParamSpec.Basis.BasisAct

/-!
# Coherent Born formula grouped by a physical label

This module groups the maintained coherent Born formula by a physical label: `bandReadsProb_eq_fibre_sum`
writes the band Born read of a coherent family as a squared-amplitude fibre sum, and
`bandReadsProb_eq_finite_fibre_sum` does so for a finite structured label. The hypotheses specify the bits
read by a band and collisions of actual computational basis indices; they do not assume a probability
distribution. Coset instantiations must retain both representative indices in the label until their
normalization is summed.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisBandFibreProbability

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisFourierReadout
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-- The actual band Born read of a coherent family is the squared-amplitude fibre sum
when the supplied physical read and collision facts hold. -/
theorem bandReadsProb_eq_fibre_sum {ι : Type} (dim : Nat) (ws : List Nat) (v : Nat)
    (S : Finset ι) (α : ι → ℂ) (basis : ι → Nat → Bool) (read label : ι → Nat) (r : Nat)
    (hw : ∀ w ∈ ws, w < dim)
    (hread : ∀ a ∈ S, (∀ p ∈ ws.zipIdx, basis a p.1 = Nat.testBit v p.2) ↔ read a = v)
    (hcollision : ∀ a ∈ S, ∀ b ∈ S,
      funbool_to_nat dim (basis a) = funbool_to_nat dim (basis b) ↔
        read a = read b ∧ label a = label b)
    (hlabel : ∀ a ∈ S, label a < r) :
    bandReadsProb dim ws v (superOf dim S α basis) =
      ∑ z : Fin r, ((Complex.normSq (∑ a ∈ S.filter (fun a ↦ read a = v),
        (if label a = z.val then (1 : ℂ) else 0) * α a) : ℝ) : ℂ) := by
  rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket,
    bandReadsProb_of_sum_outer dim ws v S α basis hw]
  let T := S.filter (fun a ↦ read a = v)
  have hgram :
      (∑ a ∈ S, ∑ b ∈ S,
        if (∀ p ∈ ws.zipIdx, basis a p.1 = Nat.testBit v p.2) ∧
            funbool_to_nat dim (basis a) = funbool_to_nat dim (basis b)
        then α a * (starRingEnd ℂ) (α b) else 0) =
      ∑ a ∈ T, ∑ b ∈ T,
        (α a * star (α b)) * (if label a = label b then (1 : ℂ) else 0) := by
    simp only [T, Finset.sum_filter, starRingEnd_apply]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hva : read a = v
    · rw [ite_eq_left hva]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hvb : read b = v
      · rw [ite_eq_left hvb]
        by_cases hl : label a = label b
        · have hsel : (∀ p ∈ ws.zipIdx, basis a p.1 = Nat.testBit v p.2) ∧
              funbool_to_nat dim (basis a) = funbool_to_nat dim (basis b) :=
            ⟨(hread a ha).mpr hva, (hcollision a ha b hb).mpr ⟨hva.trans hvb.symm, hl⟩⟩
          rw [ite_eq_left hsel, ite_eq_left hl, mul_one]
        · have hsel : ¬ ((∀ p ∈ ws.zipIdx, basis a p.1 = Nat.testBit v p.2) ∧
              funbool_to_nat dim (basis a) = funbool_to_nat dim (basis b)) :=
            fun h ↦ hl ((hcollision a ha b hb).mp h.2).2
          rw [ite_eq_right hsel, ite_eq_right hl, mul_zero]
      · have hsel : ¬ ((∀ p ∈ ws.zipIdx, basis a p.1 = Nat.testBit v p.2) ∧
            funbool_to_nat dim (basis a) = funbool_to_nat dim (basis b)) := by
          intro h
          exact hvb (((hcollision a ha b hb).mp h.2).1.symm.trans hva)
        rw [ite_eq_right hsel, ite_eq_right hvb]
    · rw [ite_eq_right hva]
      apply Finset.sum_eq_zero
      intro b _
      exact ite_eq_right (fun h ↦ hva ((hread a ha).mp h.1))
  rw [hgram]
  exact gram_eq_fibre_normSq T α label r id
    (fun a ha ↦ ⟨⟨label a, hlabel a (Finset.mem_filter.mp ha).1⟩, rfl⟩)
    (fun a b h ↦ Fin.ext h)

/-- The same maintained Gram formula with a finite structured label. In particular,
the label may be a modular residue together with both finite coset indices. -/
theorem bandReadsProb_eq_finite_fibre_sum {ι β : Type} [Fintype β] [DecidableEq β]
    (dim : Nat) (ws : List Nat) (v : Nat) (S : Finset ι) (α : ι → ℂ)
    (basis : ι → Nat → Bool) (read : ι → Nat) (label : ι → β)
    (hw : ∀ w ∈ ws, w < dim)
    (hread : ∀ a ∈ S, (∀ p ∈ ws.zipIdx, basis a p.1 = Nat.testBit v p.2) ↔ read a = v)
    (hcollision : ∀ a ∈ S, ∀ b ∈ S,
      funbool_to_nat dim (basis a) = funbool_to_nat dim (basis b) ↔
        read a = read b ∧ label a = label b) :
    bandReadsProb dim ws v (superOf dim S α basis) =
      ∑ z : β, ((Complex.normSq (∑ a ∈ S.filter (fun a ↦ read a = v),
        (if label a = z then (1 : ℂ) else 0) * α a) : ℝ) : ℂ) := by
  let e := Fintype.equivFin β
  have he (a b : ι) : (e (label a)).val = (e (label b)).val ↔ label a = label b := by
    rw [Fin.val_inj, e.apply_eq_iff_eq]
  have h := bandReadsProb_eq_fibre_sum dim ws v S α basis read
    (fun a ↦ (e (label a)).val) (Fintype.card β) hw hread
    (fun a ha b hb ↦ by simpa only [he a b] using! hcollision a ha b hb)
    (fun a _ ↦ (e (label a)).isLt)
  rw [h]
  symm
  apply Fintype.sum_equiv e
  intro z
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  have hez : (e (label a)).val = (e z).val ↔ label a = z := by
    rw [Fin.val_inj, e.apply_eq_iff_eq]
  simp only [hez]

#verify_clean bandReadsProb_eq_fibre_sum
#verify_clean bandReadsProb_eq_finite_fibre_sum

end FormalRV.QParamSpec.BasisBandFibreProbability
