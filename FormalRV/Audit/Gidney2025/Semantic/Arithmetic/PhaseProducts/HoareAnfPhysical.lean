import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPRow
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackPhysical

/-!
# Physical validity of the ANF product, table and release commands

This module proves the physical validity of the ANF product, table and release commands: `product_comOK`,
`table_comOK`, `release_cell_comOK`, `release_inner_comOK` and `release_comOK`, with `double_power`. Every
bound is a wire-layout premise, discharged separately from the caller's source guard.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareAnfPhysical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open GidneyEkera2021.SemanticProof (ppOuterCom ppInnerCom)
open HoareModAddBackPhysical (cRz_wellTyped)
open PPRelease

private theorem double_power (i k : Nat) (hi : i < k) : 2 ^ i + 2 ^ i ≤ 2 ^ k := by
  have h : (2 : Nat) ^ i * 2 ≤ 2 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem product_comOK (dim ab pp k : Nat) (hk : 0 < k)
    (ha : ab + k ≤ pp) (hp : pp + 2 ^ k ≤ dim) :
    ComOK (GidneyEkera2021.HoarePowerProductCoh.command dim ab pp k) := by
  have htwo : 2 ≤ 2 ^ k := by
    simpa using! (Nat.pow_le_pow_right (n := 2) (by omega) hk)
  unfold GidneyEkera2021.HoarePowerProductCoh.command
  refine .useq (.embedU (.app1 (by omega)))
    (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
      (comOK_foldl _ _ _ .cskip ?_))
  intro t ht
  rw [List.mem_range] at ht
  have hi : 1 + t < k := by omega
  have hh := double_power (1 + t) k hi
  have hz : 0 < 2 ^ (1 + t) := Nat.two_pow_pos _
  unfold ppOuterCom
  refine .useq (.embedU (.app2 (by omega) (by omega) (by omega)))
    (comOK_foldl _ _ _ .cskip ?_)
  intro s hs
  rw [List.mem_range] at hs
  unfold ppInnerCom
  exact .embedU (BaseUCom.CCX_well_typed _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega))

theorem table_comOK (dim A W pp pb st tOff : Nat) (tb : Nat → Nat)
    (hp : pp + A ≤ dim) (hd : ∀ j < W, pb + st * j < pp) :
    ComOK (TableLoop.tblAllCom dim tb tOff pp pb st W A) := by
  unfold TableLoop.tblAllCom
  refine comOK_foldl _ _ _ .cskip ?_
  intro s hs
  rw [List.mem_range] at hs
  unfold TableLoop.tblOuterCom
  refine comOK_foldl _ _ _ .cskip ?_
  intro j hj
  rw [List.mem_range] at hj
  have hh := hd j hj
  unfold TableLoop.tblInnerCom
  split
  · exact .embedU (.app2 (by omega) (by omega) (by omega))
  · exact .cskip

theorem release_cell_comOK (dim a b anc slot : Nat) (lam : ℝ)
    (ha : a < dim) (hb : b < dim) (hn : anc < dim) (hs : slot < dim) (hab : a ≠ b) :
    ComOK (relCell dim a b anc slot lam) :=
  .useq (.embedU (.app1 hn)) (.useq (.meas hn (.embedU (.app1 hs)) .cskip)
    (.meas hs (.useq (.embedU (cRz_wellTyped dim a b lam ha hb hab))
      (.embedU (.app1 hn))) .cskip))

theorem release_inner_comOK (dim k ab pp i cb : Nat) (lam : ℝ)
    (hi : i < k) (ha : ab + k ≤ pp) (hp : pp + 2 ^ k ≤ dim)
    (hc : cb + (2 ^ (k - 1 - i) - 1) ≤ dim) :
    ComOK (relInnerBlk dim k ab pp i cb lam) := by
  have hh := double_power (k - 1 - i) k (by omega)
  unfold relInnerBlk
  refine comOK_foldl _ _ _ .cskip ?_
  intro s hs
  rw [List.mem_range] at hs
  apply release_cell_comOK <;> omega

theorem release_comOK (dim k ab pp cb : Nat) (lam : ℝ)
    (ha : ab + k ≤ pp) (hp : pp + 2 ^ k ≤ dim)
    (hc : cb + (2 ^ k - k - 1) ≤ dim) : ComOK (ppReleaseCom dim k ab pp cb lam) := by
  have hz : 0 < 2 ^ k := Nat.two_pow_pos _
  unfold ppReleaseCom relMeasPhase relUndo
  refine .useq (comOK_foldl _ _ _ .cskip ?_)
    (.useq (comOK_foldl _ _ _ .cskip ?_) (.embedU (.app1 (by omega))))
  · intro i hi
    rw [List.mem_range] at hi
    apply release_inner_comOK dim k ab pp i _ lam hi ha hp
    have he := wsum_relW k (i + 1) (by omega)
    have hl := Nat.lt_two_pow_self (n := k - (i + 1))
    change wsum (relW k) i + relW k i + 2 ^ (k - (i + 1)) + (i + 1) = 2 ^ k at he
    change wsum (relW k) i + (2 ^ (k - 1 - i) - 1) +
      2 ^ (k - (i + 1)) + (i + 1) = 2 ^ k at he
    have heq : k - (i + 1) = k - 1 - i := by omega
    rw [heq] at he hl
    omega
  · intro i hi
    rw [List.mem_range] at hi
    have ht : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
    have hi0 := Nat.two_pow_pos i
    exact .embedU (.app2 (by omega) (by omega) (by omega))

#verify_clean product_comOK
#verify_clean table_comOK
#verify_clean release_cell_comOK
#verify_clean release_inner_comOK
#verify_clean release_comOK

end FormalRV.Audit.Gidney2025.HoareAnfPhysical
