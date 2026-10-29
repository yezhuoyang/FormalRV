import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.QParamSpec.Hoare.Measure.MeasuredOrder
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh

/-!
# Footprints of the power-product release command

This module proves that each release cell avoids the wires it does not name (`release_cell_avoids`) and that
every release record lies in its authored measurement budget (`release_avoids`). The compute command's
footprint `command_avoids` is in `SharedGadgets/Semantic/Arithmetic/PhaseProducts/HoarePowerProductCoh`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open HoarePowerProductCoh (command)
open SemanticProof (ppInnerCom ppOuterCom)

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

#verify_clean release_avoids

end FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport
