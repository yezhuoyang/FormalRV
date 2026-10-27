import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphAssertions

/-!
# Prepared source states and the selected readout branch

This module computes the exact prepared source states of the readout row and their selected readout branch:
the input and output vectors and densities (`input_vector`, `input_density`, `output_density`), the selected
branch at each reading `m` (`selected`), and the uniform branch weight (`uniform`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphDensity

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Audit.Gidney2025.HoareReadoutContracts (mxChain)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (inputKet outputKet)
open ReadoutGraphAssertions (Values graphWord coefficient)
open ReadoutGraphFamily (input output sign)
open ReadoutGraphMask (Clean mask masked_sum)

noncomputable def indices (v : String → Nat) : Finset Nat :=
  (Finset.range (2 ^ v "dim")).filter
    (fun z ↦ Clean (v "W") (v "base") (v "stride") (v "cb") (Nat.testBit z))

theorem mem_indices (v : String → Nat) (z : Nat) : z ∈ indices v ↔
    z < 2 ^ v "dim" ∧
      Clean (v "W") (v "base") (v "stride") (v "cb") (Nat.testBit z) := by
  simp [indices]

theorem input_vector (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) :
    Ket.toVec defs (F + 2) c (v "dim") inputKet =
      ∑ z ∈ indices v, c.lookupAmp "α" z •
        f_to_vec (v "dim") (input (v "base") (v "stride") (v "W") (graphWord c v z) z) := by
  rw [ReadoutGraphAssertions.input_vector F c v hc]
  exact masked_sum _ _ _ _ _ _ _ _

theorem output_vector (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) :
    Ket.toVec defs (F + 2) c (v "dim") outputKet =
      ∑ z ∈ indices v,
        (c.lookupAmp "α" z * sign (v "W") (v "mr") (graphWord c v z) /
          (Real.sqrt (2 ^ v "W") : ℂ)) •
          f_to_vec (v "dim") (output (v "cb") (v "W") (v "mr") z) := by
  rw [ReadoutGraphAssertions.output_vector F c v hc]
  unfold indices
  rw [← masked_sum (v "W") (v "base") (v "stride") (v "cb")
    (Finset.range (2 ^ v "dim"))
    (fun z ↦ c.lookupAmp "α" z * sign (v "W") (v "mr") (graphWord c v z) /
      (Real.sqrt (2 ^ v "W") : ℂ)) Nat.testBit
    (fun z ↦ f_to_vec (v "dim") (output (v "cb") (v "W") (v "mr") z))]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  unfold coefficient
  ring

theorem input_density (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) :
    PreparedState defs (F + 2) c (v "dim") { ket := inputKet } =
      superOf (v "dim") (indices v) (c.lookupAmp "α")
        (fun z ↦ input (v "base") (v "stride") (v "W") (graphWord c v z) z) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [input_vector F c v hc]
  exact (superOf_eq_ket _ _ _ _).symm

theorem sqrt_inverse (w : Nat) :
    (Real.sqrt ((1 / 2 : ℝ) ^ w) : ℂ) = (Real.sqrt (2 ^ w) : ℂ)⁻¹ := by
  rw [div_pow, one_pow, one_div, Real.sqrt_inv, Complex.ofReal_inv]

theorem output_density (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) :
    PreparedState defs (F + 2) c (v "dim") { ket := outputKet } =
      (1 / 2 : ℂ) ^ v "W" • superOf (v "dim") (indices v)
        (fun z ↦ c.lookupAmp "α" z * sign (v "W") (v "mr") (graphWord c v z))
        (output (v "cb") (v "W") (v "mr")) := by
  have hv : Ket.toVec defs (F + 2) c (v "dim") outputKet =
      (Real.sqrt ((1 / 2 : ℝ) ^ v "W") : ℂ) •
        ∑ z ∈ indices v, (c.lookupAmp "α" z * sign (v "W") (v "mr") (graphWord c v z)) •
          f_to_vec (v "dim") (output (v "cb") (v "W") (v "mr") z) := by
    rw [output_vector F c v hc, sqrt_inverse, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_smul]
    congr 1
    ring
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [hv, RecordPartition.density_sqrt_weight _ (by positivity), superOf_eq_ket]
  norm_num

theorem selected (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hs : 0 < v "stride")
    (hf : ∀ k < v "W", v "base" + v "stride" * k < v "dim")
    (hr : v "cb" + v "W" ≤ v "dim")
    (sep : ∀ i j, i < v "W" → j < v "W" →
      v "base" + v "stride" * i ≠ v "cb" + j)
    (m : Fin (2 ^ v "W")) (hm : v "mr" = m.val) :
    RecordPartition.branch (v "dim") (v "cb") (v "W") m
      (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
        (PreparedState defs (F + 2) c (v "dim") { ket := inputKet })) =
      PreparedState defs (F + 2) c (v "dim") { ket := outputKet } := by
  rw [input_density F c v hc, output_density F c v hc, hm]
  apply ReadoutGraphFamily.selected _ _ _ _ _ hs hf hr sep
  · intro z hz k hk
    exact ((mem_indices v z).mp hz).2 k hk |>.1
  · intro z hz k hk
    exact ((mem_indices v z).mp hz).2 k hk |>.2

theorem uniform (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hs : 0 < v "stride")
    (hf : ∀ k < v "W", v "base" + v "stride" * k < v "dim")
    (hr : v "cb" + v "W" ≤ v "dim")
    (sep : ∀ i j, i < v "W" → j < v "W" →
      v "base" + v "stride" * i ≠ v "cb" + j)
    (hv : ValidState (PreparedState defs (F + 2) c (v "dim") { ket := inputKet }))
    (m : Fin (2 ^ v "W")) :
    bandReadsProb (v "dim") (FormalRV.QParamSpec.BasisRail.strideWires (v "cb") 1 (v "W"))
      m.val (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
        (PreparedState defs (F + 2) c (v "dim") { ket := inputKet })) =
      1 / (2 : ℂ) ^ v "W" := by
  rw [input_density F c v hc] at hv ⊢
  exact ReadoutGraphFamily.uniform _ _ _ _ _ hs hf hr sep _ _ _
    (fun z hz ↦ ((mem_indices v z).mp hz).1)
    (fun z hz k hk ↦ (((mem_indices v z).mp hz).2 k hk).1)
    (fun z hz k hk ↦ (((mem_indices v z).mp hz).2 k hk).2) hv m

#verify_clean input_vector
#verify_clean output_vector
#verify_clean input_density
#verify_clean output_density
#verify_clean selected
#verify_clean uniform

end ReadoutGraphDensity

end FormalRV.Audit.Gidney2025
