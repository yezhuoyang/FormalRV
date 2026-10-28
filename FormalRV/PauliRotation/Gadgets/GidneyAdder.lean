import FormalRV.PauliRotation.Compiler.GateBridge
import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderResource
import FormalRV.Arithmetic.ModularAdder.Gidney.TimeCount

/-!
# The Gidney ripple-carry adders compiled to Pauli rotations

This module compiles the Gidney ripple-carry adders to Pauli rotations through `GateBridge`: the
canonical faithful no-measurement adder `gidneyRot` (from `gidney_adder`, T-count `14·(n+2)`), the
carry-clean patched variant `gidneyPatchedRot` that the modular-adder layer builds on
(`14·(n+2)`), and the forward-faithful reverse-patched composition `gidneyForwardRevRot`
(`7·(n+2)`). Each has a `_countPi8` T-count theorem, and the first two have correctness instances
at 2 bits (`gidneyRot_denote_2`, `gidneyPatchedRot_denote_2`). The cost-only skeleton gates of
`RippleCarryAdderCostSkeleton.lean`, which have the right T-count but not the carry logic, are not
compiled here.
-/

namespace FormalRV.PauliRotation

open FormalRV.PPM.Prog
open FormalRV.Resource
open FormalRV.Arithmetic

/-! ## §1. The canonical faithful adder. -/

/-- The faithful no-measurement Gidney adder as a rotation program. -/
def gidneyRot (n : Nat) : RotProg := gateRotSchedule (gidney_adder n)

/-- **Rotation T-count = `14·(n+2)`** (the family's `n ≥ 2` shape). -/
theorem gidneyRot_countPi8 (n : Nat) :
    countPi8 (gidneyRot (n + 2)) = 14 * (n + 2) := by
  rw [gidneyRot, gateRotSchedule_countPi8, gidney_adder_tcount]

/-- Correctness instance (the 2-bit faithful adder). -/
theorem gidneyRot_denote_2 :
    RotProg.denote (width (gidney_adder 2)) (gidneyRot 2)
      = seqDenote _ (gateRots (gidney_adder 2)) :=
  gateRotSchedule_denote _ _ (by decide) (Nat.le_refl _)

/-! ## §2. The carry-clean patched adder (what `ModularAdder/Gidney` uses). -/

/-- The patched (carry-clearing) adder as a rotation program. -/
def gidneyPatchedRot (n : Nat) : RotProg :=
  gateRotSchedule (gidney_adder_full_faithful_no_measurement_patched n)

theorem gidneyPatchedRot_countPi8 (n : Nat) :
    countPi8 (gidneyPatchedRot (n + 2)) = 14 * (n + 2) := by
  rw [gidneyPatchedRot, gateRotSchedule_countPi8,
      tcount_gidney_adder_full_faithful_no_measurement_patched]

theorem gidneyPatchedRot_denote_2 :
    RotProg.denote (width (gidney_adder_full_faithful_no_measurement_patched 2))
        (gidneyPatchedRot 2)
      = seqDenote _ (gateRots (gidney_adder_full_faithful_no_measurement_patched 2)) :=
  gateRotSchedule_denote _ _ (by decide) (Nat.le_refl _)

/-! ## §3. The forward-faithful reverse-patched composition. -/

/-- The forward + patched-reverse composition as a rotation program. -/
def gidneyForwardRevRot (n : Nat) : RotProg :=
  gateRotSchedule (gidney_adder_forward_faithful_full_reverse_patched n)

theorem gidneyForwardRevRot_countPi8 (n : Nat) :
    countPi8 (gidneyForwardRevRot (n + 2)) = 7 * (n + 2) := by
  rw [gidneyForwardRevRot, gateRotSchedule_countPi8,
      tcount_gidney_adder_forward_faithful_full_reverse_patched]

end FormalRV.PauliRotation
