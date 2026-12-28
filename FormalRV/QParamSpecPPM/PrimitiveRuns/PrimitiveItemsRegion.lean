import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunRegion

/-!
# Resource closure for relocated primitive cells

This module proves resource closure for an explicitly relocated list of primitive cells: under
`Support`, `frame` gives the frame closure and `capsule` the interval capsule. This allows the VM to
compact unused reserved sites without changing any data operator.
-/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.PrimitiveItemsRegion
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.QParamSpecPPM.ExactRunComposition FormalRV.QParamSpecPPM.PrimitiveRotation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.PrimitiveRunCertificate

structure Support (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (is : List Item) : Prop where
  primitive : ∀ i ∈ is, depth i.rotation≤3
  resources : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation
  cleanBounded : ∀ i ∈ is, ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation, w<dim
  separated : is.Pairwise (fun a b =>
    ∀ w ∈ PrimitiveRotation.clean cfg b.before env ae b.rotation,
      w ∉ touched cfg a.before env ae a.site a.rotation)

theorem frame (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim D M lo hi : Nat) (is : List Item) (h : Support cfg env ae dim is)
    (hpool : ∀ i ∈ is, ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation,
      w ∈ pool M lo hi)
    (ht : ∀ i ∈ is, ∀ w ∈ touched cfg i.before env ae i.site i.rotation, D≤w)
    (kept : List Nat) (hk : ∀ w ∈ kept, w<D) :
    FrameClosedOn dim kept (pool M lo hi) (junkFrom (stages cfg env ae dim is) id) := by
  apply PrimitiveRunFrame.extend
  · intro s hs
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    apply PrimitiveRotation.frame_closed cfg i.before env ae i.site dim i.rotation
      (h.primitive i hi') (h.resources i hi') kept
    intro w hw hkw
    have := ht i hi' w hw
    have := hk w hkw
    omega
  · apply pairwise_map_of_mem _ _ _ _ _ h.separated
    intro a ha b hb hab ρ hρ
    exact PrimitiveRotation.junk_preserves_clean cfg a.before env ae a.site dim a.rotation
      (h.primitive a ha) (h.resources a ha) _ (h.cleanBounded b hb) hab ρ hρ
  · exact fun _ _ => rfl
  · intro s hs ρ hρ
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    exact cleanOn_mono (hpool i hi') hρ

theorem capsule (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (dim D M lo hi : Nat) (is : List Item) (Cs : BaseCom dim) (h : Support cfg env ae dim is)
    (hlo : lo≤hi) (hD : D≤lo) (hhi : hi≤M) (hM : M<dim)
    (hpool : ∀ i ∈ is, ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation,
      w ∈ pool M lo hi)
    (ht : ∀ i ∈ is, ∀ w ∈ touched cfg i.before env ae i.site i.rotation, D≤w ∧ w<hi)
    (hf : ∀ w, D≤w → ComFresh w Cs)
    (hl : LowersUpToJunkOn (cleanPool (stages cfg env ae dim is))
      (commandFrom (stages cfg env ae dim is) Com.cskip) Cs
      (junkFrom (stages cfg env ae dim is) id)) :
    Capsule dim D M lo hi (commandFrom (stages cfg env ae dim is) Com.cskip)
      Cs (junkFrom (stages cfg env ae dim is) id) := by
  refine ⟨hlo,hD,hhi,hM,?_,hf,?_,?_,?_,?_⟩
  · apply lowersUpToJunkOn_mono ?_ hl
    intro w hw
    obtain ⟨s,hs,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    exact hpool i hi' w hw
  · intro C hC
    apply PrimitiveRunResources.fold_commutes _ C ?_ id (junkCommutesWith_id C)
    intro s hs
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    exact PrimitiveRunResources.primitive_commutes cfg i.before env ae i.site dim i.rotation
      (h.primitive i hi') (h.resources i hi') C (fun w hw => hC w (ht i hi' w hw).1)
  · intro a b ha hb
    apply PrimitiveRunRegion.fold_preserves (pool M a b) _ ?_ id (fun _ h => h)
    intro s hs
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    apply PrimitiveRotation.junk_preserves_clean cfg i.before env ae i.site dim i.rotation
      (h.primitive i hi') (h.resources i hi') (pool M a b) (pool_bounds dim M a b hb hM)
    intro w hw htw
    rw [mem_pool] at hw
    have := (ht i hi' w htw).2
    omega
  · exact frame cfg env ae dim D M lo hi is h hpool (fun i hi' w hw => (ht i hi' w hw).1)
  · intro U hU
    apply PrimitiveRunRegion.fold_local U _ ?_ id (resourceLocal_id U)
    intro s hs
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    exact PrimitiveRunResources.primitive_local cfg i.before env ae i.site dim i.rotation
      (h.primitive i hi') U (fun w hw => hU w (ht i hi' w hw).1)

#verify_clean capsule
end FormalRV.QParamSpecPPM.PrimitiveItemsRegion
