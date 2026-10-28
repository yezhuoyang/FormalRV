import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunResources
import FormalRV.QParamSpecPPM.Regions.RegionComposition

/-!
# Primitive rotation runs as interval capsules

This module shows that a checked finite rotation run instantiates the same interval capsule used by
parametric program loops: `fold_local` and `fold_preserves` handle the step fold, and `frame` and
`capsule` give the region results. Spatial premises concern evaluated addresses only.
-/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.PrimitiveRunRegion
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.TResourceComposition
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.QParamSpecPPM.ExactRunComposition FormalRV.QParamSpecPPM.PrimitiveRotation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.PrimitiveRunCertificate

theorem fold_local {dim : Nat} (U : Square dim) (ss : List (Step dim))
    (h : ∀ s ∈ ss, ResourceLocal U s.junk) :
    ∀ J0, ResourceLocal U J0 → ResourceLocal U (junkFrom ss J0) := by
  induction ss with
  | nil => intro _ h; exact h
  | cons s ss ih =>
    intro J0 h0
    exact ih (fun t ht => h t (by simp [ht])) (s.junk ∘ J0)
      (resourceLocal_comp U J0 s.junk h0 (h s (by simp)))

theorem fold_preserves {dim : Nat} (W : List Nat) (ss : List (Step dim))
    (h : ∀ s ∈ ss, ∀ ρ, CleanOn dim W ρ → CleanOn dim W (s.junk ρ)) :
    ∀ J0, (∀ ρ, CleanOn dim W ρ → CleanOn dim W (J0 ρ)) →
      ∀ ρ, CleanOn dim W ρ → CleanOn dim W (junkFrom ss J0 ρ) := by
  induction ss with
  | nil => intro _ h; exact h
  | cons s ss ih =>
    intro J0 h0
    exact ih (fun t ht => h t (by simp [ht])) (s.junk ∘ J0)
      (fun ρ hρ => h s (by simp) _ (h0 ρ hρ))

theorem frame (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D M lo hi : Nat) (base : GExpr) (rs : List RotSym) (data : List Nat)
    (h : Ready cfg st env ae dim base rs data)
    (hpool : ∀ i ∈ items cfg base 0 st rs,
      ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation, w ∈ pool M lo hi)
    (ht : ∀ i ∈ items cfg base 0 st rs,
      ∀ w ∈ touched cfg i.before env ae i.site i.rotation, D≤w)
    (kept : List Nat) (hk : ∀ w ∈ kept, w<D) :
    FrameClosedOn dim kept (pool M lo hi)
      (junkFrom (stages cfg env ae dim (items cfg base 0 st rs)) id) := by
  apply PrimitiveRunFrame.extend
  · intro s hs
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    apply PrimitiveRotation.frame_closed cfg i.before env ae i.site dim i.rotation
      (h.primitive i.rotation (rotation_mem cfg st base rs i hi')).2 (h.resources i hi') kept
    intro w hw hkw
    have := ht i hi' w hw
    have := hk w hkw
    omega
  · apply pairwise_map_of_mem _ _ _ _ _ h.separated
    intro a ha b hb hab ρ hρ
    exact PrimitiveRotation.junk_preserves_clean cfg a.before env ae a.site dim a.rotation
      (h.primitive a.rotation (rotation_mem cfg st base rs a ha)).2 (h.resources a ha)
      _ (h.cleanBounded b hb) hab ρ hρ
  · exact fun _ _ => rfl
  · intro s hs ρ hρ
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    exact cleanOn_mono (hpool i hi') hρ

/-- The channel proof is the already checked local run certificate. All added premises
are address inclusion, source-wire freshness, or scalar bounds. -/
theorem capsule (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D M lo hi : Nat) (base : GExpr) (rs : List RotSym) (data : List Nat)
    (Cs : BaseCom dim) (h : Ready cfg st env ae dim base rs data)
    (hlo : lo≤hi) (hD : D≤lo) (hhi : hi≤M) (hM : M<dim)
    (hpool : ∀ i ∈ items cfg base 0 st rs,
      ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation, w ∈ pool M lo hi)
    (ht : ∀ i ∈ items cfg base 0 st rs,
      ∀ w ∈ touched cfg i.before env ae i.site i.rotation, D≤w ∧ w<hi)
    (hf : ∀ w, D≤w → ComFresh w Cs)
    (hl : LowersUpToJunkOn (cleanPool (stages cfg env ae dim (items cfg base 0 st rs)))
      (commandFrom (stages cfg env ae dim (items cfg base 0 st rs)) Com.cskip) Cs
      (junkFrom (stages cfg env ae dim (items cfg base 0 st rs)) id)) :
    Capsule dim D M lo hi (commandFrom (stages cfg env ae dim (items cfg base 0 st rs)) Com.cskip)
      Cs (junkFrom (stages cfg env ae dim (items cfg base 0 st rs)) id) := by
  refine ⟨hlo,hD,hhi,hM,?_,hf,?_,?_,?_,?_⟩
  · apply lowersUpToJunkOn_mono ?_ hl
    intro w hw
    obtain ⟨s,hs,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    exact hpool i hi' w hw
  · intro C hC
    exact PrimitiveRunResources.commutes cfg st env ae dim base rs data h C
      (fun i hi' w hw => hC w (ht i hi' w hw).1)
  · intro a b ha hb
    apply fold_preserves (pool M a b) _ ?_ id (fun _ h => h)
    intro s hs
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    apply PrimitiveRotation.junk_preserves_clean cfg i.before env ae i.site dim i.rotation
      (h.primitive i.rotation (rotation_mem cfg st base rs i hi')).2 (h.resources i hi')
      (pool M a b) (pool_bounds dim M a b hb hM)
    intro w hw htw
    rw [mem_pool] at hw
    have := (ht i hi' w htw).2
    omega
  · exact frame cfg st env ae dim D M lo hi base rs data h hpool
      (fun i hi' w hw => (ht i hi' w hw).1)
  · intro U hU
    apply fold_local U _ ?_ id (resourceLocal_id U)
    intro s hs
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hs
    exact PrimitiveRunResources.primitive_local cfg i.before env ae i.site dim i.rotation
      (h.primitive i.rotation (rotation_mem cfg st base rs i hi')).2 U
      (fun w hw => hU w (ht i hi' w hw).1)

#verify_clean capsule
end FormalRV.QParamSpecPPM.PrimitiveRunRegion
