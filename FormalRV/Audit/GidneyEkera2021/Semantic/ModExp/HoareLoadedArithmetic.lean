import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCopyWindow
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Runway.HoareRunwayValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareUnlookPhaseupCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup
import FormalRV.Examples.Lookup.SegCohSpecSide
import FormalRV.QParamSpec.Basis.BasisAct
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute

/-!
# The data action of the loaded lookup/add cell

The loaded lookup/add cell makes two coherent address copies, runs the arithmetic channel, then undoes
the copies. This module defines its data action `loadedAddAction`, expressed with the register decoder:
only the target word changes, to the target plus the table entry addressed by the two source bands,
modulo `2^n`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedArithmetic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.BasisMulConst
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.Arithmetic
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open HoareCopyWindow

/-- The data action established by the loaded cell, expressed using the maintained
register decoder. Only the target word changes; the address is read from two source bands. -/
def loadedAddAction (we wm n es ss rb tOff : Nat) (T : Nat → Nat)
    (f : Nat → Bool) (q : Nat) : Bool :=
  if rb ≤ q ∧ q < rb + n then
    ((decodeReg (fun i => rb + i) n f + T (tOff +
      (decodeReg (fun i => es + i) we f + 2 ^ we * decodeReg (fun i => ss + i) wm f))) %
        2 ^ n).testBit (q - rb)
  else f q

end FormalRV.Audit.GidneyEkera2021.HoareLoadedArithmetic
