import FormalRV.QParamPPM.Quarter.GenericQuarterChannel

/-!
# Resource junk after assembling the four recorded branches

This module proves that the four recorded measurement branches of a quarter-rotation, once
corrected, equal a reference channel `U` applied after a record mix on `r0`.
`four_branch_sum_junk` sums the four uniform first-outcome branches into
`conjBy U (mixOn dim r0 (recorded r1 P1 reference))`, and `recorded_four_branches_junk` composes it
with `recorded_four_branches` to state the same for the corrected two-record channel.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericQuarterChannel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamSpecPPM.Junk
open Matrix

/-- The four uniform first-outcome branches are exactly the reference measurement and record mix. -/
theorem four_branch_sum_junk {dim r0 r1 : Nat} (hr01 : r0 ≠ r1)
    (U : Square dim) (hU0 : CommutesAt U r0) (hU1 : CommutesAt U r1)
    (P1 : Bool → Square dim) (reference : DensityMat dim) :
    (1 / 2 : ℂ) •
      (conjBy (pad_u dim r1 σx) (conjBy (pad_u dim r0 σx)
        (conjBy U (conjBy (P1 true) reference))) +
      conjBy (pad_u dim r1 σx) (conjBy U (conjBy (P1 true) reference)) +
      conjBy (pad_u dim r0 σx) (conjBy U (conjBy (P1 false) reference)) +
      conjBy U (conjBy (P1 false) reference)) =
        conjBy U (mixOn dim r0 (recorded r1 P1 reference)) := by
  rw [mixOn_conjBy]
  simp only [recorded, conjBy_smul_arg, conjBy_add,
    conjBy_comm_of (hU0 σx), conjBy_comm_of (hU1 σx),
    conjBy_comm_of (pad_u_disjoint_comm' dim r0 r1 σx σx hr01)]
  refine congrArg (fun M ↦ (1 / 2 : ℂ) • M) ?_
  abel

theorem recorded_four_branches_junk {dim r0 r1 : Nat}
    (hr0 : r0 < dim) (hr1 : r1 < dim) (hr01 : r0 ≠ r1)
    (D0 D1 U : Square dim) (P0 P1 : Bool → Square dim)
    (hD00 : CommutesAt D0 r0) (hD01 : CommutesAt D0 r1)
    (hD10 : CommutesAt D1 r0) (hD11 : CommutesAt D1 r1)
    (hU0 : CommutesAt U r0) (hU1 : CommutesAt U r1)
    (hP00 : ∀ b, CommutesAt (P0 b) r0) (hP01 : ∀ b, CommutesAt (P0 b) r1)
    (hP10 : ∀ b, CommutesAt (P1 b) r0) (hP11 : ∀ b, CommutesAt (P1 b) r1)
    (τ reference : DensityMat dim)
    (h0 : SuppAt dim r0 false τ) (h1 : SuppAt dim r1 false τ)
    (hb : ∀ b b', conjBy (chosen D1 b')
      (conjBy (chosen D0 b) (conjBy (P1 b') (conjBy (P0 b) τ))) =
        (1 / 2 : ℂ) • conjBy U (conjBy (P1 b') reference)) :
    corrected D1 r1 (corrected D0 r0 (recorded r1 P1 (recorded r0 P0 τ))) =
      conjBy U (mixOn dim r0 (recorded r1 P1 reference)) := by
  rw [recorded_four_branches hr0 hr1 hr01 D0 D1 P0 P1 hD00 hD01 hD10 hD11
    hP00 hP01 hP10 hP11 τ h0 h1 _ hb]
  exact four_branch_sum_junk hr01 U hU0 hU1 P1 reference

end FormalRV.QParamPPM.GenericQuarterChannel

#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.four_branch_sum_junk
#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.recorded_four_branches_junk
