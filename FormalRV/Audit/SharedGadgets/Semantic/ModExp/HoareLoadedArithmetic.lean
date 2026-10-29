import FormalRV.Audit.Semantic.Shared.Lookup.PhaseAction
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.DeterministicOutcomes
import FormalRV.Examples.Grover.Readout
import FormalRV.Examples.Lookup.Rows
import FormalRV.QParamSpec.Basis.Arithmetic.MulConstBasis
import FormalRV.QParamSpec.Basis.Arithmetic.RunwayAddBasis
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.QParamSpec.Basis.Phase.PhaseTablePacking
import FormalRV.QParamSpec.Basis.Readout.Readout
import FormalRV.QParamSpec.Basis.StridedBand
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.Hoare.PairRange
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct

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
