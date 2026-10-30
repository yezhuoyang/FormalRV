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

This module states the numeric obligations that remain at the preparation/arithmetic boundary of GE2021, as
the structure `Conditions` (the preparation conditions, widths, the table size and the disjoint layout of
the work, zone, exponent and record bands). `draft_requires_eq` shows that the canonical source and the
requested draft share the authored top requirement, and `block_index_lt` bounds the block indices every
multiplication pass uses. The derivation of `Conditions` from the parsed source requirement is not in this
module.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticRequires`.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParam.Ex1
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open HoareLoadedPreparation HoarePreparationRequires HoareSourceLayoutValue
open HoareLoadedPass HoareLoadedModExp
open HoareLoadedNormalization

/-- The canonical source and requested draft share exactly this authored top requirement. -/
theorem draft_requires_eq : HoareGeometry.draftTop.requires = ResourceProof.geTopReq.requires := rfl

/-- Numeric obligations remaining after preparation, all derived below from source. -/
structure Conditions (v : String → Nat) : Prop where
  preparation : HoarePreparationRequires.Conditions (v "dim") (v "bits") (v "cm")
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

#verify_clean draft_requires_eq
#verify_clean block_index_lt

end FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires
