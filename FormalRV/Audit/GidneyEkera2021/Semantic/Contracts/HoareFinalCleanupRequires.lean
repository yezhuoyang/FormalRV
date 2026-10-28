import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport
import FormalRV.QParamSpec.Hoare.Readout.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute

/-!
# Geometry of the GE2021 top-level cleanup

This module decodes the region geometry the top-level cleanup of `ge2021Ideal` reads from the source:
the address-zone and exponent lengths (`zoneLength`, `exponentLength`), the record bases
(`measurementBase`, `residueRecordBase`), and `Geometry`, the ordered regions of the machine and the
terminal record capacity extracted from the top row.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareFinalCleanupRequires

open scoped BigOperators Classical
open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.Hoare
open HoareSourceLayoutValue

def zoneLength (v : String → Nat) : Nat :=
  v "numWinMul" * (2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
    2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2))

def exponentLength (v : String → Nat) : Nat := v "numMults" * v "wExp"

def measurementBase (v : String → Nat) : Nat :=
  v "ctrl" + 1 + ResourceProof.measLaChainN (v "wExp") (v "wMul") (v "W")
    (v "numMults") (v "numWinMul")

def residueRecordBase (v : String → Nat) : Nat := measurementBase v + exponentLength v

/-- Ordered regions and terminal record capacity extracted from the actual top row. -/
structure Geometry (v : String → Nat) : Prop where
  bits_positive : 0 < v "bits"
  work_disjoint : v "pBase" + (2 * v "bits" + 1) ≤ v "wBase"
  work_zones : v "wBase" + (2 * v "bits" + 1) ≤ v "addrZone"
  zones_accumulator : v "addrZone" + zoneLength v ≤ v "accBase"
  accumulator_adder : v "accBase" + v "bits" ≤ v "addBase"
  adder_exponent : v "addBase" + v "bits" + 1 ≤ v "expWire"
  exponent_copy : v "expWire" + exponentLength v ≤ v "recBase"
  copy_control : v "recBase" + exponentLength v ≤ v "ctrl"
  terminal_records : residueRecordBase v + (2 * v "bits" + 1) ≤ v "dim"

end FormalRV.Audit.GidneyEkera2021.HoareFinalCleanupRequires
