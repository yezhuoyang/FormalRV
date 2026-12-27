import FormalRV.QParamSpecPPM.Regions.ApproximateRegionComposition
import FormalRV.QParamSpecPPM.Semantics.ApproximateSpec

/-!
# Postconditions on retained data are invisible to resource maps

This module proves that the local resource map cannot change a postcondition that names only retained
data wires. Writer projectors commute with every operation outside their explicitly listed wires, proved
once from the padded-band construction (`padBand_commutesAt`, `writer_proj_commutesAt`); general kets use
the capsule's strong frame closure after its source command (`postWiresBelow`, `junkInvisible`). Only
wire bounds and initial resource cleanliness are client premises; no per-program postcondition
preservation or global channel estimate is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpecPPM.PostconditionLocality

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.RegionComposition

/-- The band's projector commutes with every single-wire matrix outside the band's wires.
Neither pairwise distinctness nor normalization is needed for this support fact. -/
theorem padBand_commutesAt (dim : Nat) (ws : List Nat)
    (matrices : Nat → Matrix (Fin 2) (Fin 2) ℂ) (r : Nat) (hr : r ∉ ws) :
    CommutesAt (padBand dim ws matrices) r := by
  intro V
  rw [padBand_eq_prod]
  apply Commute.list_prod_left
  intro P hP
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
  have hpw : p.1 ∈ ws := by
    have hm : p.1 ∈ ws.zipIdx.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    simpa using! hm
  exact pad_u_disjoint_comm' dim p.1 r _ _ (fun he => hr (he ▸ hpw))

/-- Every writer flavour uses the same padded-band support law. -/
theorem writer_proj_commutesAt (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (writer : Writer) (r : Nat) (hr : r ∉ Writer.wires de fuel c writer) :
    CommutesAt (Writer.proj de fuel c dim writer) r := by
  induction writer with
  | ketConst b band =>
    rw [writer_ketConst_is_padBand]
    exact padBand_commutesAt dim (band.wires de fuel c) _ r hr
  | ketE e band =>
    rw [writer_ketE_is_padBand]
    exact padBand_commutesAt dim (band.wires de fuel c) _ r hr
  | ketPlus band =>
    rw [writer_ketPlus_is_padBand]
    exact padBand_commutesAt dim (band.wires de fuel c) _ r hr
  | ketMinus band =>
    rw [writer_ketMinus_is_padBand]
    exact padBand_commutesAt dim (band.wires de fuel c) _ r hr
  | tensor a b iha ihb =>
    have ha : r ∉ Writer.wires de fuel c a := fun h => hr (List.mem_append_left _ h)
    have hb : r ∉ Writer.wires de fuel c b := fun h => hr (List.mem_append_right _ h)
    rw [writer_tensor_is_mul]
    exact (iha ha).mul (ihb hb)

/-- The postcondition's actual interpreted support fits inside the retained data prefix. -/
noncomputable def postWiresBelow (de : DefEnv) (fuel : Nat) (c : Ctx) (D : Nat)
    (post : Assertion) : Prop :=
  match Assertion.asWriter post with
  | some writer => ∀ w ∈ Writer.wires de fuel c writer, w < D
  | none => ∀ w ∈ Ket.wires de fuel c post.ket, w < D

/-- Derive the existing specification transport premise from a local compilation capsule.
The writer arm uses resource locality; the general-ket arm uses actual source cleanliness and
the strong data-marginal frame guarantee. -/
theorem junkInvisible {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (packet : ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hwires : postWiresBelow de fuel c D post) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M lo hi) ρ) :
    ApproximateSpec.junkInvisible de fuel c dim post J (c_eval Cs ρ) := by
  unfold ApproximateSpec.junkInvisible
  cases hw : Assertion.asWriter post with
  | some writer =>
    simp only [hw]
    apply packet.resource_local
    intro r hr
    apply writer_proj_commutesAt
    intro hmem
    have hlt : r < D := (show ∀ w ∈ Writer.wires de fuel c writer, w < D from
      by simpa only [postWiresBelow, hw] using! hwires) r hmem
    omega
  | none =>
    simp only [hw]
    apply packet.frame (Ket.wires de fuel c post.ket)
      (by simpa only [postWiresBelow, hw] using! hwires)
    exact packet.source_preserves lo hi packet.record_after packet.record_before ρ hρ

#verify_clean padBand_commutesAt
#verify_clean writer_proj_commutesAt
#verify_clean junkInvisible

end FormalRV.QParamSpecPPM.PostconditionLocality
