import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwCount
import Mathlib.Data.Finset.SymmDiff

/-!
# Support discrepancy under injective steps

An equal-amplitude family's support moves under an injective step as a set. A step maps the ideal support
into the next ideal support except at bad labels (`step_symmDiff`), so the actual and ideal supports drift
apart by at most twice the bad labels per step (`steps_symmDiff`). The set lemmas
`card_symmDiff_add_inter` and `card_symmDiff_triangle'` support the count.
-/

set_option autoImplicit false

namespace GERunway

open scoped BigOperators symmDiff

theorem card_symmDiff_add_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at ht
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  omega

/-- one step: the image of the ideal support leaves the next ideal support only at bad labels -/
theorem step_symmDiff {ι α : Type*} [DecidableEq ι] [DecidableEq α] (S : Finset ι)
    (I I' : ι → α) (hI : Set.InjOn I S) (hI' : Set.InjOn I' S) (f : α → α)
    (hf : Function.Injective f) (good : ι → Prop) [DecidablePred good]
    (hgood : ∀ a ∈ S, good a → f (I a) ∈ S.image I') :
    ((S.image I).image f ∆ S.image I').card ≤ 2 * (S.filter (fun a ↦ ¬ good a)).card := by
  have hX : ((S.image I).image f).card = S.card := by
    rw [Finset.image_image, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact hI ha hb (hf hab)
  have hY : (S.image I').card = S.card := Finset.card_image_of_injOn hI'
  have hsub : (S.filter good).image (f ∘ I) ⊆ (S.image I).image f ∩ S.image I' := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haS, hag⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_inter.mpr ⟨by rw [Finset.image_image]; exact Finset.mem_image_of_mem _ haS,
      hgood a haS hag⟩
  have hgcard : ((S.filter good).image (f ∘ I)).card = (S.filter good).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact hI (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (hf hab)
  have hint := Finset.card_le_card hsub
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := S) good
  have := card_symmDiff_add_inter ((S.image I).image f) (S.image I')
  omega

theorem card_symmDiff_triangle' {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (s ∆ u).card ≤ (s ∆ t).card + (t ∆ u).card :=
  (Finset.card_le_card (symmDiff_triangle s t u)).trans (Finset.card_union_le _ _)

/-- per-step discrepancies accumulate along injective steps -/
theorem steps_symmDiff {α : Type*} [DecidableEq α] (phys ideal : Nat → Finset α)
    (f : Nat → α → α) (hf : ∀ k, Function.Injective (f k)) (err : Nat → Nat)
    (h0 : phys 0 = ideal 0) (hphys : ∀ k, phys (k + 1) = (phys k).image (f k))
    (hstep : ∀ k, ((ideal k).image (f k) ∆ ideal (k + 1)).card ≤ err k) :
    ∀ k, (phys k ∆ ideal k).card ≤ ∑ i ∈ Finset.range k, err i := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    calc (phys (k + 1) ∆ ideal (k + 1)).card
        ≤ (phys (k + 1) ∆ (ideal k).image (f k)).card +
            ((ideal k).image (f k) ∆ ideal (k + 1)).card := card_symmDiff_triangle' _ _ _
      _ = (phys k ∆ ideal k).card + ((ideal k).image (f k) ∆ ideal (k + 1)).card := by
          rw [hphys, ← Finset.image_symmDiff _ _ (hf k), Finset.card_image_of_injective _ (hf k)]
      _ ≤ (∑ i ∈ Finset.range k, err i) + err k := Nat.add_le_add ih (hstep k)
      _ = ∑ i ∈ Finset.range (k + 1), err i := (Finset.sum_range_succ _ _).symm

end GERunway

#verify_clean GERunway.step_symmDiff
#verify_clean GERunway.steps_symmDiff
