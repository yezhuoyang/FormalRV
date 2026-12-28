import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoarePreparationRequires
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareTableRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticRequires

/-!
# Numeric conditions at the preparation/arithmetic boundary

This module states the numeric obligations that remain at the preparation/arithmetic boundary of
GE2021, as the structure `Conditions` (the preparation conditions, widths, the table size and the
disjoint layout of the work, zone, exponent and record bands). `readoutTopRow_requires_eq` shows
that the program and the readout-resource source share the authored top requirement, and
`block_index_lt` bounds the block indices every multiplication pass uses. The derivation of
`Conditions` from the parsed source requirement is not in this module.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticRequires`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires

open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParam.Ex1
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.Audit.SharedGadgets.HoareLoadedPreparation
  FormalRV.Audit.SharedGadgets.HoarePreparationRequires
  FormalRV.Audit.GidneyEkera2021.HoareSourceLayoutValue
open FormalRV.Audit.SharedGadgets.HoareLoadedPass FormalRV.Audit.SharedGadgets.HoareLoadedModExp
open FormalRV.Audit.SharedGadgets.HoareLoadedNormalization

/-- The program and the readout-resource source share exactly this authored top requirement. -/
theorem readoutTopRow_requires_eq : HoareGeometry.readoutTopRow.requires =
    ResourceProof.geTopReq.requires := rfl

/-- Numeric obligations remaining after preparation, all derived below from source. -/
structure Conditions (v : String → Nat) : Prop where
  preparation : SharedGadgets.HoarePreparationRequires.Conditions (v "dim") (v "bits") (v "cm")
    (v "N") (v "Ninv") (v "pBase") (v "wBase") (v "accBase") (v "addBase")
    (v "expWire") (v "numMults" * v "wExp") (v "ctrl")
  width : 2 ≤ v "wExp" + v "wMul"
  bits_positive : 0 < v "bits"
  gap : v "gSep" = v "bits"
  piece : v "pieceLen" = v "bits"
  table_width : v "W" ≤ v "bits"
  table_size : v "tSize" = 2 ^ (v "wExp" + v "wMul")
  source_copy_fits : v "numWinMul" * v "wMul" ≤ 2 * v "bits" + 1
  work_disjoint : v "pBase" + (2 * v "bits" + 1) ≤ v "wBase"
  work_before_zones : v "wBase" + (2 * v "bits" + 1) ≤ v "addrZone"
  zones_before_exponent : v "addrZone" + v "numWinMul" * zoneSpan (v "wExp") (v "wMul") ≤
    v "expWire"
  records_fit : v "ctrl" + 1 + v "numMults" *
    (2 * (v "numWinMul" * recordSpan (v "wExp") (v "wMul") (v "W"))) ≤ v "dim"

#verify_clean readoutTopRow_requires_eq
#verify_clean SharedGadgets.HoareArithmeticRequires.block_index_lt

end FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires
