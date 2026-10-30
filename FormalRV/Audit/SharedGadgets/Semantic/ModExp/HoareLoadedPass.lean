import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedLoop
import FormalRV.QParamSpec.Hoare.Measure.MeasuredRange
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.ChainUnlookup
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareUnlookPhaseupCoh
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh

/-!
# Workspace and record strides of the source multiplication pass

This module defines the source's inline workspace and record strides of one multiplication pass,
`zoneSpan` and `recordSpan`, which the pass's loop invariant shares.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedPass

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisMulConst
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf bandOf_append)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (tripOff)
open HoareLoadedArithmetic HoareLoadedLoop

/-- The source's inline workspace and record strides, shared by its loop invariant. -/
abbrev zoneSpan (we wm : Nat) :=
  2 * (we + wm) + 2 ^ ((we + wm) / 2) + 2 ^ ((we + wm) - (we + wm) / 2)

abbrev recordSpan (we wm W : Nat) :=
  (2 ^ (we + wm) - 1) + (W + (2 ^ ((we + wm) / 2) - (we + wm) / 2 - 1) +
    (2 ^ ((we + wm) - (we + wm) / 2) - ((we + wm) - (we + wm) / 2) - 1))

end FormalRV.Audit.GidneyEkera2021.HoareLoadedPass
