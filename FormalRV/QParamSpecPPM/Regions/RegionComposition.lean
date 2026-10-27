import FormalRV.QParamSpecPPM.Capsules.JunkFoldSupport
import FormalRV.QParamSpecPPM.Capsules.ResourceCommutation

/-!
# Sequential local certificates over fresh record intervals

This module composes local certificates sequentially over an explicit interval of fresh VM records.
`pool` is the clean pool of an interval (`mem_pool`, `pool_sub`, `pool_bounds`), `Capsule` is the local
certificate, and `Capsule.seq` and `exact_operation` compose and create capsules. Only the parity
workspace is shared, and the record interval advances monotonically. The retained register includes both
source data and source output records.
-/
set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TResourceComposition

def pool (M lo hi : Nat) : List Nat := M :: List.range' lo (hi-lo)

theorem mem_pool (M lo hi w : Nat) :
    w ∈ pool M lo hi ↔ w=M ∨ lo≤w ∧ w<hi := by
  by_cases h : lo≤hi
  · simp only [pool, List.mem_cons, List.mem_range'_1, Nat.add_sub_of_le h]
  · have he : hi-lo=0 := Nat.sub_eq_zero_of_le (by omega)
    simp only [pool, he, List.range'_zero, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · exact Or.inl
    · intro hw
      rcases hw with hw | hw
      · exact hw
      · omega

theorem pool_sub (M a b c d : Nat) (hac : a≤c) (hdb : d≤b) :
    ∀ w ∈ pool M c d, w ∈ pool M a b := by
  intro w hw
  rw [mem_pool] at hw ⊢
  omega

theorem pool_bounds (dim M lo hi : Nat) (hh : hi≤M) (hM : M<dim) :
    ∀ w ∈ pool M lo hi, w<dim := by
  intro w hw
  rw [mem_pool] at hw
  omega

structure Capsule (dim D M lo hi : Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) : Prop where
  ordered : lo≤hi
  record_after : D≤lo
  record_before : hi≤M
  syndrome_lt : M<dim
  lowering : LowersUpToJunkOn (pool M lo hi) Cp Cs J
  source_fresh : ∀ w, D≤w → ComFresh w Cs
  commutes : ∀ C : BaseCom dim, (∀ w, D≤w → ComFresh w C) → JunkCommutesWith J C
  preserves_future : ∀ a b, hi≤a → b≤M → ∀ ρ,
    CleanOn dim (pool M a b) ρ → CleanOn dim (pool M a b) (J ρ)
  frame : ∀ data : List Nat, (∀ w ∈ data, w<D) → FrameClosedOn dim data (pool M lo hi) J
  resource_local : ∀ U : Square dim, (∀ w, D≤w → CommutesAt U w) → ResourceLocal U J

theorem Capsule.source_preserves {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (h : Capsule dim D M lo hi Cp Cs J)
    (a b : Nat) (ha : D≤a) (hb : b≤M) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M a b) ρ) : CleanOn dim (pool M a b) (c_eval Cs ρ) := by
  apply cleanOn_c_eval_of_fresh (pool_bounds dim M a b hb h.syndrome_lt) Cs ?_ hρ
  intro w hw
  rw [mem_pool] at hw
  have h0 := h.record_after
  have h1 := h.ordered
  have h2 := h.record_before
  exact h.source_fresh w (by omega)

theorem Capsule.command_preserves {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (h : Capsule dim D M lo hi Cp Cs J)
    (a b : Nat) (ha : hi≤a) (hb : b≤M) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M lo hi) ρ) (hV : CleanOn dim (pool M a b) ρ) :
    CleanOn dim (pool M a b) (c_eval Cp ρ) := by
  rw [h.lowering ρ hρ]
  exact h.preserves_future a b ha hb _
    (h.source_preserves a b (by have h0 := h.record_after; have h1 := h.ordered; omega) hb ρ hV)

theorem Capsule.seq {dim D M a b c : Nat} {P1 P2 S1 S2 : BaseCom dim}
    {J1 J2 : DensityMat dim → DensityMat dim}
    (h1 : Capsule dim D M a b P1 S1 J1) (h2 : Capsule dim D M b c P2 S2 J2) :
    Capsule dim D M a c (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1) := by
  refine ⟨h1.ordered.trans h2.ordered, h1.record_after, h2.record_before, h1.syndrome_lt,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lowersUpToJunkOn_useq h1.lowering h2.lowering
      (h1.commutes S2 h2.source_fresh)
      (fun _ h => cleanOn_mono (pool_sub M a c a b (by omega) h2.ordered) h)
      (fun ρ h => h1.command_preserves b c (by omega) h2.record_before ρ
        (cleanOn_mono (pool_sub M a c a b (by omega) h2.ordered) h)
        (cleanOn_mono (pool_sub M a c b c h1.ordered (by omega)) h))
  · intro w hw
    exact ⟨h1.source_fresh w hw, h2.source_fresh w hw⟩
  · intro C hC
    exact junkCommutesWith_comp (h1.commutes C hC) (h2.commutes C hC)
  · intro x y hx hy ρ hρ
    exact h2.preserves_future x y hx hy _
      (h1.preserves_future x y (h2.ordered.trans hx) hy ρ hρ)
  · intro data hd
    exact QuarterFrameClosure.frameClosed_comp (h1.frame data hd) (h2.frame data hd)
      (fun _ h => cleanOn_mono (pool_sub M a c a b (by omega) h2.ordered) h)
      (fun ρ h => h1.preserves_future b c (by omega) h2.record_before ρ
        (cleanOn_mono (pool_sub M a c b c h1.ordered (by omega)) h))
  · intro U hU
    exact resourceLocal_comp U J1 J2 (h1.resource_local U hU) (h2.resource_local U hU)

/-- A resource-free source operation fits between allocated gadgets without consuming slots. -/
theorem exact_operation (dim D M r : Nat) (hr : D≤r) (hrM : r≤M) (hM : M<dim)
    (C : BaseCom dim) (hf : ∀ w, D≤w → ComFresh w C) :
    Capsule dim D M r r C C id :=
  ⟨le_refl r, hr, hrM, hM, lowersUpToJunkOn_refl _ C, hf,
    fun C _ => junkCommutesWith_id C, fun _ _ _ _ _ h => h,
    fun data _ => frameClosed_id _ data _, fun _ _ _ => rfl⟩

#verify_clean Capsule.seq
#verify_clean Capsule.command_preserves
end FormalRV.QParamSpecPPM.RegionComposition
