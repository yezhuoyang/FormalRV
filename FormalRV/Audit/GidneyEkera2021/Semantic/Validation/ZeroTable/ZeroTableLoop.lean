import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.RelocAdder
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCopyWindow
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.Frame.UnitaryFrame
import FormalRV.Examples.Lookup.SegCohGeneric
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.Arithmetic.RunwayAddBasis
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.ZeroTable.ZeroTableWitness
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport

/-!
# Zero-table regression: the record layout of the source loop

This module defines the record layout for the zero-table source loop of GE2021 at the `ZeroTableWitness`
dimension: `recordBase i = 72 + 4 * i`, the four-record block `recordBlock`, and the accumulated list
`records`. The loop keeps its reusable arithmetic and QROM ancillas clean and consumes exactly four fresh
records per loaded lookup/add; the invariant is to use the existing cell predicates and record mixture, and
its program proof the canonical range rule. This module states only the layout, not that proof.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.ZeroTableLoop

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Audit.GidneyEkera2021.ZeroTableWitness (dim)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geGadgets)

def recordBase (i : Nat) : Nat := 72 + 4 * i

def recordBlock (i : Nat) : List Nat :=
  (recordBase i + 3) :: recBand (recordBase i) 2

def records : Nat → List Nat
  | 0 => []
  | i + 1 => recordBlock i ++ records i

end FormalRV.Audit.GidneyEkera2021.ZeroTableLoop
