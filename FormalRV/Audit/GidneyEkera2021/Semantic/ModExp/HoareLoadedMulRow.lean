import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExpWriters
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableContract
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.MarginalComposition

/-!
# Layout of GE2021's `gMultiplicationRwLoaded` row

This module states the band endpoints of GE2021's `gMultiplicationRwLoaded` row (both windowed
passes of one multiplication step) — `exponentStop`, `recordStop`, with
`HoareLoadedModExpWriters.zoneStop` — and `Layout`, the geometry its `requires` states.
`Layout.family` shows that every member of the row's full-register family (`Σ z e x y`, every wire
named) meets that layout. The sections for the row's superposition, normal form, pass action and
`Block` hold no declarations in this module.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedMulRow

open scoped BigOperators
open Matrix
open FormalRV.Core FormalRV.Core.BaseCom FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.Arithmetic (decodeReg)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geGadgets)
open FormalRV.Audit.SharedGadgets.ResourceProof (measLookupAddN)
open FormalRV.Audit.SharedGadgets.HoareLoadedPass (recordSpan)
open FormalRV.Audit.SharedGadgets.HoareLoadedArithmetic (loadedAddAction)
open FormalRV.Audit.SharedGadgets.HoareLoadedLoop (loaded_fold_values)
open FormalRV.Audit.SharedGadgets.HoareLoadedStateValue (passSumN updateN mulPN mulWN)

open FormalRV.Audit.Shared.HoareLookupAddWriters (rangeValue_at)
open FormalRV.Audit.SharedGadgets.HoareLookupAddWriters (rangeZero_at)
open FormalRV.Audit.SharedGadgets.HoareSourceLayoutValue (registerWidth)
open FormalRV.Audit.GidneyEkera2021.HoareSourceLayoutValue (windowWidth zone_stride_value)

/-! ## §3 The supported layout and the writers' values -/

open FormalRV.Audit.SharedGadgets.HoareLoadedModExpWriters (zoneStop)
def exponentStop (v : String → Nat) : Nat := v "eBase" + (v "eWin" + 1) * v "wExp"
def recordStop (v : String → Nat) : Nat :=
  v "cb" + 2 * (v "numWinMul" * recordSpan (v "wExp") (v "wMul") (v "W"))

/-- the geometry the row's `requires` states (decoded below) -/
structure Layout (v : String → Nat) : Prop where
  bits_pos : 0 < v "bits"
  gap : v "gSep" = v "bits"
  piece : v "pieceLen" = v "bits"
  we_pos : 0 < v "wExp"
  wm_pos : 0 < v "wMul"
  source_fits : v "numWinMul" * v "wMul" ≤ 2 * v "bits" + 1
  data_order : v "pBase" + (2 * v "bits" + 1) ≤ v "wBase"
  data_zones : v "wBase" + (2 * v "bits" + 1) ≤ v "addrZone"
  zones_exponent : zoneStop v ≤ v "eBase"
  exponent_control : exponentStop v ≤ v "ctrl"
  control_records : v "ctrl" < v "cb"
  records_fit : recordStop v ≤ v "dim"
  word_fit : v "W" ≤ v "bits"

/-! ## §6 Records are excluded from the output; every wire is named by the input -/

open FormalRV.Audit.SharedGadgets.HoareLoadedModExpWriters (familyValues family_lookup)

theorem Layout.family (v : String → Nat) (h : Layout v) (z e x y : Nat) :
    Layout (familyValues v z e x y) := by
  rcases h with ⟨hn, hg, hp, hwe, hwm, hfit, hpw, hwz, hze, hec, hcr, hdim, hW⟩
  constructor
  · simpa [familyValues] using hn
  · simpa [familyValues] using hg
  · simpa [familyValues] using hp
  · simpa [familyValues] using hwe
  · simpa [familyValues] using hwm
  · simpa [familyValues] using hfit
  · simpa [familyValues] using hpw
  · simpa [familyValues] using hwz
  · simpa [familyValues, zoneStop] using hze
  · simpa [familyValues, exponentStop] using hec
  · simpa [familyValues] using hcr
  · simpa [familyValues, recordStop] using hdim
  · simpa [familyValues] using hW

end FormalRV.Audit.GidneyEkera2021.HoareLoadedMulRow
