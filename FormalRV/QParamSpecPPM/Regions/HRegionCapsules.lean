import FormalRV.QParamSpecPPM.Regions.HLoopRegion
import FormalRV.QParamSpecPPM.Regions.RegionComposition

/-!
# H cells and layers as interval capsules

This module shows that H cells and layers instantiate the shared interval-composition contract: `single`
for one cell and `layer` for a parametric layer, with `single_local`, `cell_subset` and `loop_subset`.
-/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.HRegionCapsules
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TResourceComposition

theorem single_local (dim D AB MB : Nat) (hDA : D≤AB) (hDM : D≤MB)
    (U : Square dim) (hU : ∀ w, D≤w → CommutesAt U w) :
    ResourceLocal U (HRegion.junk dim AB MB) := by
  have hf (k : Nat) : ResourceLocal U (HRegion.leafJunk dim AB MB k) :=
    qrJunk_resourceLocal U (hU (AB+k) (by omega)) (hU (MB+3*k) (by omega))
      (hU (MB+3*k+1) (by omega)) (hU (MB+3*k+2) (by omega))
  exact resourceLocal_comp U _ _ (hf 0) (resourceLocal_comp U _ _ (hf 1) (hf 2))

theorem cell_subset (M MB : Nat) : ∀ w ∈ HRegion.clean M MB, w ∈ pool M MB (MB+9) := by
  intro w hw
  rw [mem_pool]
  simp only [HRegion.clean, List.mem_cons, List.not_mem_nil, or_false] at hw
  omega

theorem single (dim D Q AB MB M : Nat) (hQ : Q<D) (hDA : D≤AB)
    (hAR : AB+3≤MB) (hRM : MB+9≤M) (hM : M<dim) :
    Capsule dim D M MB (MB+9) (HRegion.command dim Q AB MB M)
      (Com.embedU (BaseUCom.H Q)) (HRegion.junk dim AB MB) := by
  refine ⟨by omega, by omega, hRM, hM,
    lowersUpToJunkOn_mono (cell_subset M MB)
      (HRegion.lowering dim Q AB MB M (by omega) hAR hRM hM), ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    change w ≠ Q
    omega
  · intro C hf
    apply HRegion.junk_commutes dim AB MB (by omega) hAR C
    intro p hp w hw
    simp only [HRegion.privateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact hf w (by omega)
  · intro a b ha hb
    apply HRegion.junk_preserves dim AB MB (by omega) (pool M a b)
      (pool_bounds dim M a b hb hM)
    intro p hp w hw
    rw [mem_pool] at hw
    simp only [HRegion.privateWires, List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  · intro data hd ρ hρ
    apply HRegion.frame_closed dim AB MB M hAR hRM hM data ?_ ρ
      (cleanOn_mono (cell_subset M MB) hρ)
    intro p hp w hw hwd
    have hwD := hd w hwd
    simp only [HRegion.privateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · exact single_local dim D AB MB hDA (by omega)

theorem loop_subset (n MB M : Nat) :
    ∀ w ∈ HLoopRegion.clean n MB M, w ∈ pool M MB (MB+9*n) := by
  intro w hw
  obtain ⟨k,hk,hw⟩ := List.mem_flatMap.mp hw
  have hk := List.mem_range.mp hk
  rw [HLoopRegion.clean_mem] at hw
  rw [mem_pool]
  omega

theorem layer (dim n D Q AB MB M : Nat) (h : HLoopRegion.Regions dim n Q AB MB M)
    (hQD : Q+n≤D) (hDA : D≤AB) (hDM : D≤MB) :
    Capsule dim D M MB (MB+9*n) (HLoopRegion.command dim n Q AB MB M)
      (HLoopRegion.source dim n Q) (HLoopRegion.junk dim n AB MB) := by
  have ha := h.anc_before; have hr := h.rec_before; have hm := h.syndrome_lt
  refine ⟨by omega, hDM, hr, hm,
    lowersUpToJunkOn_mono (loop_subset n MB M) (HLoopRegion.lowering dim n Q AB MB M h),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply ResourceCommutation.fresh_foldl (List.range n) (HLoopRegion.S dim Q) Com.cskip trivial
    intro k hk
    have hk := List.mem_range.mp hk
    change w ≠ Q+k
    omega
  · intro C hf
    apply HLoopRegion.commutes dim n Q AB MB M h C
    intro k hk p hp w hw
    rw [HLoopRegion.private_mem] at hw
    exact hf w (by omega)
  · intro a b ha' hb
    apply HLoopRegion.preserves_clean dim n Q AB MB M h (pool M a b)
      (pool_bounds dim M a b hb hm)
    intro k hk p hp w hw
    rw [mem_pool] at hw
    rw [HLoopRegion.private_mem]
    omega
  · intro data hd ρ hρ
    apply HLoopRegion.frame_closed dim n Q AB MB M h data ?_ ρ
      (cleanOn_mono (loop_subset n MB M) hρ)
    intro k hk p hp w hw hwd
    have hwD := hd w hwd
    rw [HLoopRegion.private_mem] at hw
    omega
  · intro U hU
    apply JunkFoldSupport.resource_local U _ _ ?_ id (resourceLocal_id U)
    intro k hk
    exact single_local dim D (AB+3*k) (MB+9*k) (by omega) (by omega) U hU

#verify_clean single
#verify_clean layer
end FormalRV.QParamSpecPPM.HRegionCapsules
