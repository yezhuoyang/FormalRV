import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.QParamSpec.Hoare.Measure.MeasuredOrder

/-!
# Footprints of the power-product compute and release commands

This module proves the footprints shared by the power-product commands: the compute command touches only
its address and product registers (`command_avoids`), each release cell avoids the wires it does not name
(`release_cell_avoids`), and every release record lies in its authored measurement budget
(`release_avoids`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open HoarePowerProductCoh (command)
open SemanticProof (ppInnerCom ppOuterCom)

/-- The existing power-product command touches only its address and product registers. -/
theorem command_avoids (dim k ab pp q : Nat) (hk : 0 < k)
    (ha : ∀ j, j < k → q ≠ ab + j) (hp : ∀ s, s < 2 ^ k → q ≠ pp + s) :
    ComAvoids q (command dim ab pp k) := by
  have hpow : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (show (1 : Nat) ≤ 2 by omega) hk
  refine ComAvoids.useq
    (ComAvoids.embedU _ ((BaseUCom.fresh_X q pp).mp (by simpa using hp 0 (by omega))))
    (ComAvoids.useq
      (ComAvoids.embedU _ ((BaseUCom.fresh_CNOT q ab (pp + 1)).mp
        ⟨by simpa using ha 0 hk, hp 1 (by omega)⟩)) ?_)
  apply ComAvoids.foldl_range
  intro t ht
  have hi : 1 + t < k := by omega
  have hle : 2 ^ ((1 + t) + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (show (1 : Nat) ≤ 2 by omega) hi
  have hp2 : 2 ^ (1 + t) + 2 ^ (1 + t) = 2 ^ ((1 + t) + 1) := by
    rw [pow_succ]; omega
  refine ComAvoids.useq
    (ComAvoids.embedU _ ((BaseUCom.fresh_CNOT q (ab + (1 + t))
      (pp + 2 ^ (1 + t))).mp
        ⟨ha _ hi, hp _ (by have := Nat.one_le_two_pow (n := 1 + t); omega)⟩)) ?_
  apply ComAvoids.foldl_range
  intro s hs
  exact ComAvoids.embedU _ ((BaseUCom.fresh_CCX q (pp + (1 + s)) (ab + (1 + t))
    (pp + (1 + s) + 2 ^ (1 + t))).mp
      ⟨hp _ (by omega), ha _ hi, by
        simpa only [Nat.add_assoc] using (hp (1 + s + 2 ^ (1 + t)) (by omega))⟩)

theorem release_cell_avoids (dim q a b anc slot : Nat) (lam : ℝ)
    (ha : q ≠ a) (hb : q ≠ b) (han : q ≠ anc) (hr : q ≠ slot) :
    ComAvoids q (Gidney2025.PPRelease.relCell dim a b anc slot lam) := by
  refine .useq (.embedU _ han) (.useq (.meas anc han.symm (.embedU _ hr) .cskip)
    (.meas slot hr.symm (.useq (.embedU _ ?_) (.embedU _ han)) .cskip))
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, BaseUCom.is_fresh]
  exact ⟨ha, ⟨ha, hb⟩, hb, ⟨ha, hb⟩, hb⟩

/-- Every power-product release record lies in its authored measurement budget. -/
theorem release_avoids (dim q k ab pp cb : Nat) (lam : ℝ)
    (ha : ∀ j < k, q ≠ ab + j) (hp : ∀ j < 2 ^ k, q ≠ pp + j)
    (hr : ∀ j < 2 ^ k - k - 1, q ≠ cb + j) :
    ComAvoids q (Gidney2025.PPRelease.ppReleaseCom dim k ab pp cb lam) := by
  open Gidney2025.PPRelease in
  refine .useq (ComAvoids.foldl_range q k _ ?_) (.useq (ComAvoids.foldl_range q k _ ?_)
    (.embedU _ (by simpa using hp 0 (Nat.two_pow_pos _))))
  · intro i hi
    apply ComAvoids.foldl_range
    intro s hs
    have hki : k - 1 - i < k := by omega
    have hpow : 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ k := by
      have hh := Nat.pow_le_pow_right (show 1 ≤ (2 : Nat) by omega)
        (show (k - 1 - i) + 1 ≤ k by omega)
      rw [pow_succ] at hh
      omega
    have hsum := Gidney2025.PPRelease.wsum_relW k (i + 1) (by omega)
    have hfull := Gidney2025.PPRelease.wsum_relW_full k
    have htail : 1 + (k - (i + 1)) ≤ 2 ^ (k - (i + 1)) := by
      have := Nat.lt_two_pow_self (n := k - (i + 1))
      omega
    apply release_cell_avoids
    · exact hp _ (by omega)
    · exact ha _ hki
    · simpa only [Nat.add_assoc] using hp (1 + s + 2 ^ (k - 1 - i)) (by omega)
    · have hh := hr (Gidney2025.PPRelease.wsum (Gidney2025.PPRelease.relW k) i + s) (by
        change s < Gidney2025.PPRelease.relW k i at hs
        change Gidney2025.PPRelease.wsum (Gidney2025.PPRelease.relW k) i +
          Gidney2025.PPRelease.relW k i + 2 ^ (k - (i + 1)) + (i + 1) = 2 ^ k at hsum
        omega)
      simpa only [Nat.add_assoc] using hh
  · intro i hi
    have hpow : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
    exact .embedU _ ⟨ha i hi, hp _ hpow⟩

#verify_clean command_avoids
#verify_clean release_avoids

end FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport
