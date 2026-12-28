import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveItemsRegion

/-!
# Local certificates for explicitly placed primitive rotations

This module is a local certificate producer for explicitly placed primitive rotations. All
hypotheses, collected in `Ready` (`Ready.support`), are finite axis, address and resource
conditions; the command, applied frame map and preservation proofs of `certificate` are assembled
from the leaf library. The list need not use the raw compiler's conservative ancilla reservation
pitch.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveItemsCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.QParamSpecPPM.PrimitiveRotation

structure Ready (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (is : List Item) (data : List Nat) : Prop where
  primitive : ∀ i ∈ is, closedE i.rotation.exp = true ∧ depth i.rotation ≤ 3
  valid : ∀ i ∈ is, DataValid cfg env ae dim i.rotation
  dataWithin : ∀ i ∈ is, ∀ w ∈ dataWires cfg env ae i.rotation, w ∈ data
  resources : ∀ i ∈ is, ResourcesReady cfg i.before env ae i.site dim i.rotation
  touchedOutside : ∀ i ∈ is, ∀ w ∈ touched cfg i.before env ae i.site i.rotation, w ∉ data
  cleanOutside : ∀ i ∈ is, ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation,
    w ∉ data
  cleanBounded : ∀ i ∈ is, ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation,
    w < dim
  separated : is.Pairwise (fun a b ↦
    ∀ w ∈ PrimitiveRotation.clean cfg b.before env ae b.rotation,
      w ∉ touched cfg a.before env ae a.site a.rotation)

theorem Ready.support {cfg : Placement} {env : VarEnv} {ae : ArrEnv} {dim : Nat}
    {is : List Item} {data : List Nat} (h : Ready cfg env ae dim is data) :
    PrimitiveItemsRegion.Support cfg env ae dim is :=
  ⟨fun i hi ↦ (h.primitive i hi).2, h.resources, h.cleanBounded, h.separated⟩

theorem certificate (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (is : List Item) (data : List Nat) (h : Ready cfg env ae dim is data) :
    FlushCertificate.Certificate dim env ae (cfg.dataOff.eval env ae) (is.map Item.rotation)
      (cleanPool (stages cfg env ae dim is))
      (commandFrom (stages cfg env ae dim is) Com.cskip)
      (junkFrom (stages cfg env ae dim is) id) 0 := by
  let Good := fun r ↦ DataValid cfg env ae dim r ∧
    ∀ w ∈ dataWires cfg env ae r, w ∈ data
  have hrot : (stages cfg env ae dim is).map Step.rotation = is.map Item.rotation := by
    simp only [stages, List.map_map, PrimitiveRotation.step, Function.comp_def]
  rw [← hrot]
  apply ExactRunComposition.compose dim env ae _ Good
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact PrimitiveRotation.certificate cfg i.before env ae i.site dim i.rotation
      (h.primitive i hi).1 (h.primitive i hi).2 (h.valid i hi) (h.resources i hi)
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact ⟨h.valid i hi, h.dataWithin i hi⟩
  · intro s hs r hr ρ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    apply PrimitiveRotation.ideal_commutes cfg i.before env ae i.site dim i.rotation r
      (h.primitive i hi).2 hr.1 _ ρ
    intro w hw hdw
    exact h.touchedOutside i hi w hw (hr.2 w hdw)
  · apply PrimitiveRunCertificate.pairwise_map_of_mem _ _ _ _ _ h.separated
    intro a ha b hb hab ρ hρ hB
    apply PrimitiveRotation.preserves_clean cfg a.before env ae a.site dim a.rotation
      (h.primitive a ha).1 (h.primitive a ha).2 (h.valid a ha) (h.resources a ha)
      _ (h.cleanBounded b hb) hab _ ρ hρ hB
    intro w hw hdw
    exact h.cleanOutside b hb w hw (h.dataWithin a ha w hdw)

#verify_clean Ready.support
#verify_clean certificate

end FormalRV.QParamSpecPPM.PrimitiveItemsCertificate
