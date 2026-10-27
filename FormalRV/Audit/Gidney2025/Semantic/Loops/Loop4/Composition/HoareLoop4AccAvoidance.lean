import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepRow
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.BandProjBasis

/-!
# Band avoidance through a record-forgetting marginal

Band avoidance transports back through a record-forgetting marginal: a positive state whose marginal is a pair
sum of labels avoiding some band values has no support on those values (`supported_avoids_of_marginal`, for
the predicate `AvoidsBand`). The accumulator bound of the fourth loop's step family is such a band condition:
`accBand` is the accumulator's value rail, `accBad` the words at or above the modulus, and `acc_avoids_iff`
shows that a label avoids them exactly when its accumulator is below the modulus.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open ReadoutGraphSupport (Supported)
open scoped BigOperators ComplexOrder

/-- A label reads none of the `bad` words on the band `ws`. -/
def AvoidsBand (ws : List Nat) (bad : Finset Nat) (u : Nat → Bool) : Prop :=
  ∀ m ∈ bad, ¬ ∀ p ∈ ws.zipIdx, u p.1 = Nat.testBit m p.2

theorem band_read_outer (dim : Nat) (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    (f g : Nat → Bool) (hf : ¬ ∀ p ∈ ws.zipIdx, f p.1 = Nat.testBit m p.2) :
    bandReadsProb dim ws m (outerOf dim f g) = 0 := by
  have hc : ¬ ∀ p ∈ ws.zipIdx, f p.1 = (fun j ↦ Nat.testBit m j) p.2 := hf
  unfold bandReadsProb outerOf
  rw [← Matrix.mul_assoc, FormalRV.QParamSpec.BasisBandProj.bandProj_mul_f_to_vec dim ws _ f hws,
    if_neg hc, Matrix.zero_mul, Matrix.trace_zero]

theorem band_read_pairs (dim : Nat) (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (hF : ∀ x ∈ T, w x ≠ 0 → ¬ ∀ p ∈ ws.zipIdx, F x p.1 = Nat.testBit m p.2) :
    bandReadsProb dim ws m (∑ x ∈ T, w x • outerOf dim (F x) (G x)) = 0 := by
  unfold bandReadsProb
  rw [Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases hw : w x = 0
  · simp [hw]
  · rw [Matrix.mul_smul, Matrix.trace_smul]
    have e := band_read_outer dim ws hws m (F x) (G x) (hF x hx hw)
    unfold bandReadsProb at e
    rw [e, smul_zero]

theorem band_read_diag (dim : Nat) (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    (sigma : DensityMat dim) (hpos : sigma.PosSemidef) (i : Fin (2 ^ dim))
    (hi : sigma i i ≠ 0) (hpat : ∀ p ∈ ws.zipIdx, labelOf dim i p.1 = Nat.testBit m p.2) :
    bandReadsProb dim ws m sigma ≠ 0 := by
  have hc : ∀ p ∈ ws.zipIdx, nat_to_funbool dim i.val p.1 = (fun j ↦ Nat.testBit m j) p.2 :=
    hpat
  unfold bandReadsProb
  rw [FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal dim ws _ hws, Matrix.trace]
  simp only [Matrix.diag, Matrix.diagonal_mul]
  intro hz
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin (2 ^ dim))),
      0 ≤ (if ∀ p ∈ ws.zipIdx, nat_to_funbool dim k.val p.1 = (fun j ↦ Nat.testBit m j) p.2
        then (1 : ℂ) else 0) * sigma k k := by
    intro k _
    apply mul_nonneg
    · split_ifs <;> norm_num
    · exact hpos.diag_nonneg
  have e := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i (Finset.mem_univ _)
  rw [if_pos hc, one_mul] at e
  exact hi e

/-- Band avoidance transports back through `forgetRest` of wires off the band, for a positive
state whose marginal is a pair sum of avoiding labels. -/
theorem supported_avoids_of_marginal {dim : Nat} {ι : Type} (K ws : List Nat)
    (hK : ∀ w ∈ K, w < dim) (hws : ∀ q ∈ ws, q < dim) (hdis : ∀ w ∈ K, ∀ q ∈ ws, q ≠ w)
    (bad : Finset Nat) (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (he : forgetRest dim K sigma =
      forgetRest dim K (∑ x ∈ T, w x • outerOf dim (F x) (G x)))
    (hmeet : ∀ x ∈ T, w x ≠ 0 → AvoidsBand ws bad (F x)) :
    Supported (AvoidsBand ws bad) sigma := by
  have hdiag : ∀ k, sigma k k ≠ 0 → AvoidsBand ws bad (labelOf dim k) := by
    intro k hk m hm hpat
    apply band_read_diag dim ws hws m sigma hpos k hk hpat
    rw [← FormalRV.QParamSpec.Hoare.bandReadsProb_forgetRest_eq ws K hK hdis m sigma, he,
      FormalRV.QParamSpec.Hoare.bandReadsProb_forgetRest_eq ws K hK hdis m]
    exact band_read_pairs dim ws hws m T w F G (fun x hx hw ↦ hmeet x hx hw m hm)
  intro i j hij
  obtain ⟨hi, hj⟩ := ReadoutGraphSupport.diag_nonzero_of_entry sigma hpos i j hij
  exact ⟨hdiag i hi, hdiag j hj⟩

theorem supported_and {dim : Nat} (A B : (Nat → Bool) → Prop) (sigma : DensityMat dim)
    (hA : Supported A sigma) (hB : Supported B sigma) :
    Supported (fun u ↦ A u ∧ B u) sigma := fun i j hij ↦
  ⟨⟨(hA i j hij).1, (hB i j hij).1⟩, ⟨(hA i j hij).2, (hB i j hij).2⟩⟩

/-- The accumulator's value rail. -/
def accBand (v : String → Nat) : List Nat := strideWires (v "accBase" + 1) 3 (v "f" + 1)

/-- The accumulator words at or above the modulus. -/
def accBad (v : String → Nat) : Finset Nat := Finset.Ico (v "trunc") (2 ^ (v "f" + 1))

theorem acc_pattern (v : String → Nat) (u : Nat → Bool) (m : Nat) :
    (∀ p ∈ (accBand v).zipIdx, u p.1 = Nat.testBit m p.2) ↔
      ∀ k < v "f" + 1, u (v "accBase" + (3 * k + 1)) = m.testBit k := by
  unfold accBand
  constructor
  · intro h k hk
    have hm : (v "accBase" + 1 + 3 * k, k) ∈ (strideWires (v "accBase" + 1) 3 (v "f" + 1)).zipIdx
        := by
      rw [FormalRV.QParamSpec.CallFrame.zipIdx_strideWires]
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    have e := h _ hm
    rw [show v "accBase" + 1 + 3 * k = v "accBase" + (3 * k + 1) by omega] at e
    exact e
  · intro h p hp
    obtain ⟨hk, he⟩ := stride_zipIdx_mem _ _ _ p hp
    rw [he, show v "accBase" + 1 + 3 * p.2 = v "accBase" + (3 * p.2 + 1) by omega]
    exact h p.2 hk

/-- A label avoids the bad accumulator words exactly when its accumulator is below the modulus. -/
theorem acc_avoids_iff (v : String → Nat) (u : Nat → Bool) :
    AvoidsBand (accBand v) (accBad v) u ↔ accW v u < v "trunc" := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h (accW v u) (Finset.mem_Ico.mpr ⟨hc, bitWord_lt _ _⟩)
    apply (acc_pattern v u _).mpr
    intro k hk
    exact (testBit_bitWord (fun k ↦ u (v "accBase" + (3 * k + 1))) _ k hk).symm
  · intro h m hm hpat
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    have e : accW v u = m := by
      apply (bitWord_eq_iff _ _ _ hm2).mpr
      exact (acc_pattern v u m).mp hpat
    omega

#verify_clean band_read_outer
#verify_clean band_read_pairs
#verify_clean band_read_diag
#verify_clean supported_avoids_of_marginal
#verify_clean supported_and
#verify_clean acc_pattern
#verify_clean acc_avoids_iff

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
