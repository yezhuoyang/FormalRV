import FormalRV.Compile.Register.Partial.PartialLogicalShadowObservation
import FormalRV.Compile.Register.WireObservationChart

/-!
# Declared input interval in a partial logical layout

This module initializes any declared input interval while setting all other source bits to zero.
Only the declared input ports must already be bound; arbitrary source holes remain zero
(`hidden_zero`). It defines the active embedding `active` (with `index`, `active_injective`,
`activeMatrix` and `active_isometry`), the input `encoder` (an isometry by `encoder_isometry`,
related to the inclusion by `inclusion`), and proves `recovers`: observing the encoded input gives
the input on the declared interval, with zeros elsewhere.
-/

namespace FormalRV.Compile.PartialLogicalInput

open PartialLogicalLayout EncodingIsometry
open scoped Matrix BigOperators

variable {sourceWidth storageWidth inputWidth : Nat}
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

theorem hidden_zero (state : Fin (2 ^ sourceWidth))
    (holes : ∀ i, ports i = none → finFunctionFinEquiv.symm state i = 0) :
    ((PartialLogicalObservation.sourceIndex ports).symm state).1 = 0 := by
  obtain ⟨⟨h, a⟩, rfl⟩ := (PartialLogicalObservation.sourceIndex ports).surjective state
  simp only [Equiv.symm_apply_apply]
  have hz : PartialLogicalObservation.sourceIndex ports (h, 0) = 0 := by
    apply finFunctionFinEquiv.symm.injective
    funext i
    by_cases hi : (ports i).isSome = true
    · have hm := (mem_support ports i).mpr hi
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
      have he : source ports j = i := hj
      rw [← he, PartialLogicalIndexBits.source_bit]
      simp only [PartialLogicalShadow.zero_bit]
    · have hn : ports i = none := by cases he : ports i <;> simp_all
      rw [PartialLogicalIndexBits.source_unbound i hn h 0 a, holes i hn,
        PartialLogicalShadow.zero_bit]
  exact ((PartialLogicalShadowObservation.source_eq_zero h 0).mp hz).1

variable {H : Type*} [Fintype H] [DecidableEq H] {selected : Fin inputWidth → Fin sourceWidth}
  (chart : WireObservationChart.Certificate selected H) (zero : H)
  (zero_index : chart.index (zero, 0) = 0)
  (bound : ∀ i, (ports (selected i)).isSome = true)

def active (j : Fin (2 ^ inputWidth)) : Fin (2 ^ (support ports).length) :=
  ((PartialLogicalObservation.sourceIndex ports).symm (chart.index (zero, j))).2

include zero_index bound in
omit [Fintype H] [DecidableEq H] in
theorem index (j : Fin (2 ^ inputWidth)) :
    PartialLogicalObservation.sourceIndex ports (0, active (ports := ports) chart zero j) =
      chart.index (zero, j) := by
  have hz := hidden_zero (ports := ports) (chart.index (zero, j)) (by
    intro i hi
    have outside : ∀ k, selected k ≠ i := by
      intro k hk
      have hb := bound k
      rw [hk, hi] at hb
      contradiction
    rw [chart.inactive i outside zero j 0, zero_index, PartialLogicalShadow.zero_bit])
  have he := (PartialLogicalObservation.sourceIndex ports).apply_symm_apply (chart.index (zero, j))
  change PartialLogicalObservation.sourceIndex ports
    (((PartialLogicalObservation.sourceIndex ports).symm (chart.index (zero, j))).1,
      active chart zero j) = _ at he
  rwa [hz] at he

omit [Fintype H] [DecidableEq H] in
include zero_index bound in
theorem active_injective : Function.Injective (active (ports := ports) chart zero) := by
  intro i j he
  have hi := index chart zero zero_index bound i
  have hj := index chart zero zero_index bound j
  rw [he] at hi
  exact (congrArg Prod.snd (chart.index.injective (hi.symm.trans hj)))

noncomputable def activeMatrix :=
  slice (fun x : Unit × Fin (2 ^ inputWidth) ↦ active (ports := ports) chart zero x.2) ()

omit [Fintype H] [DecidableEq H] in
include zero_index bound in
theorem active_isometry :
    (activeMatrix (ports := ports) chart zero).conjTranspose *
      activeMatrix (ports := ports) chart zero = 1 := by
  apply (slice_orthogonal _ ?_ () ()).trans
  · simp
  · intro x y he
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact active_injective chart zero zero_index bound he

omit [Fintype H] [DecidableEq H] in
include zero_index bound in
theorem inclusion :
    PartialLogicalObservation.inclusion ports * activeMatrix (ports := ports) chart zero =
      slice chart.index zero := by
  ext i j
  simp only [Matrix.mul_apply, activeMatrix, slice]
  rw [Finset.sum_eq_single (active (ports := ports) chart zero j)]
  · simp only [ite_true, mul_one, PartialLogicalObservation.inclusion_entry,
      index chart zero zero_index bound]
  · intro k _ hk
    simp [hk]
  · simp

variable {P : Type*} [Fintype P] [DecidableEq P]
  (c : Certificate ports) (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth)))

noncomputable def encoder :=
  PartialLogicalObservation.initial c full * activeMatrix (ports := ports) chart zero

private theorem encode_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (E : Matrix A B ℂ) (F : Matrix B C ℂ) (ρ : Matrix C C ℂ) :
    encodeDensity (E * F) ρ = encodeDensity E (encodeDensity F ρ) := by
  simp only [encodeDensity, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype H] [DecidableEq H] in
include zero_index bound in
theorem encoder_isometry :
    (encoder chart zero c full).conjTranspose * encoder chart zero c full = 1 := by
  have hi : (PartialLogicalObservation.initial c full).conjTranspose *
      PartialLogicalObservation.initial c full = 1 :=
    c.physicalLayout.initial_isometry (PartialLogicalObservation.physicalBlock c full)
  simp only [encoder, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (PartialLogicalObservation.initial c full).conjTranspose,
    hi, Matrix.one_mul]
  exact active_isometry chart zero zero_index bound

omit [Fintype H] [DecidableEq H] in
include zero_index bound in
theorem recovers (ρ : Matrix (Fin (2 ^ inputWidth)) (Fin (2 ^ inputWidth)) ℂ) :
    (PartialLogicalObservation.observation c full).run
        (encodeDensity (encoder chart zero c full) ρ) =
      encodeDensity (slice chart.index zero) ρ := by
  rw [encoder, encode_mul, PartialLogicalObservation.initial_recovers, ← encode_mul,
    inclusion chart zero zero_index bound]

#verify_clean encoder_isometry
#verify_clean recovers
#verify_clean hidden_zero
#verify_clean index
#verify_clean active_injective
#verify_clean active_isometry
#verify_clean inclusion

end FormalRV.Compile.PartialLogicalInput
