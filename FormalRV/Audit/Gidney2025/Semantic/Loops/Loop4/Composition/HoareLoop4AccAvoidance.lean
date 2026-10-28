import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3HalfATrips
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepRow
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.BandProjBasis

/-!
# Band avoidance through a record-forgetting marginal

Band avoidance transports back through a record-forgetting marginal: a positive state whose marginal is a pair
sum of labels avoiding some band values has no support on those values (`supported_avoids_of_marginal`, for
the predicate `HoareUnloop3Coherent.AvoidsBand`). The accumulator bound of the fourth loop's step family is such a band condition:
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

/-- Band avoidance transports back through `forgetRest` of wires off the band, for a positive
state whose marginal is a pair sum of avoiding labels. -/
theorem supported_avoids_of_marginal {dim : Nat} {ι : Type} (K ws : List Nat)
    (hK : ∀ w ∈ K, w < dim) (hws : ∀ q ∈ ws, q < dim) (hdis : ∀ w ∈ K, ∀ q ∈ ws, q ≠ w)
    (bad : Finset Nat) (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (he : forgetRest dim K sigma =
      forgetRest dim K (∑ x ∈ T, w x • outerOf dim (F x) (G x)))
    (hmeet : ∀ x ∈ T, w x ≠ 0 → HoareUnloop3Coherent.AvoidsBand ws bad (F x)) :
    Supported (HoareUnloop3Coherent.AvoidsBand ws bad) sigma := by
  have hdiag : ∀ k, sigma k k ≠ 0 → HoareUnloop3Coherent.AvoidsBand ws bad (labelOf dim k) := by
    intro k hk m hm hpat
    apply HoareUnloop3Coherent.band_read_diag dim ws hws m sigma hpos k hk hpat
    rw [← FormalRV.QParamSpec.Hoare.bandReadsProb_forgetRest_eq ws K hK hdis m sigma, he,
      FormalRV.QParamSpec.Hoare.bandReadsProb_forgetRest_eq ws K hK hdis m]
    exact HoareUnloop3Coherent.band_read_pairs dim ws hws m T w F G (fun x hx hw ↦ hmeet x hx hw m hm)
  intro i j hij
  obtain ⟨hi, hj⟩ := ReadoutGraphSupport.diag_nonzero_of_entry sigma hpos i j hij
  exact ⟨hdiag i hi, hdiag j hj⟩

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
    HoareUnloop3Coherent.AvoidsBand (accBand v) (accBad v) u ↔ accW v u < v "trunc" := by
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

#verify_clean supported_avoids_of_marginal
#verify_clean acc_pattern
#verify_clean acc_avoids_iff

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
