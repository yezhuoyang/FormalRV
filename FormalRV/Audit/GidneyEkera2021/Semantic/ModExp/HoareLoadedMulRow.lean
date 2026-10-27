import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExpWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableContract
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.MarginalComposition

/-! **GE2021's `gMultiplicationRwLoaded` ROW (both windowed passes of one multiplication step)
AS A `Block`.**  Port of `HoareLoadedPassRow` with the two-pass channel
(`HoareLoadedComposition.parsed_multiplication_channel`) and the source's `geMulP`/`geMulW`
    values.  The row is a full-register coherent family (`Σ z e x y`, every wire named) with a
measured record band.  Its `Block` is the density statement on the exact prepared input
(`PreparedAt.block_of_full_input`): the parsed pass command's channel is the maintained
`HoareLoadedPass.parsed_pass_channel` (the fold of the loaded cells), the per-term action is
`HoareLoadedLoop.loaded_fold_values`, and the `ensures` family is reached after forgetting the
fresh record band (`forgetRest_normalized_mix`).  The writer normal form follows
`HoareLoadedModExpWriters` with the pass row's own band endpoints. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedMulRow

open scoped BigOperators
open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Arithmetic (decodeReg)
open ResourceProof (geDefs geGadgets measLookupAddN)
open HoareLoadedPass (zoneSpan recordSpan)
open HoareLoadedArithmetic (loadedAddAction)
open HoareLoadedLoop (loaded_fold_values)
open HoareLoadedStateValue (passSumN updateN mulPN mulWN)

open HoareLookupAddWriters (rangeValue_at rangeZero_at)
open HoareSourceLayoutValue (registerWidth windowWidth zone_stride_value)

/-! ## §0 The parsed row -/

/-! ## §1 The family as a superposition -/

/-! ## §2 The tensor's pointwise normal form -/

/-! ## §3 The supported layout and the writers' values -/

def zoneStop (v : String → Nat) : Nat :=
  v "addrZone" + v "numWinMul" * zoneSpan (v "wExp") (v "wMul")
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

/-! ## §4 The input family is ready for the pass channel -/

/-! ## §5 The pass acts on the exact input tensor -/

/-! ## §6 Records are excluded from the output; every wire is named by the input -/

open HoareLoadedModExpWriters (familyValues family_lookup)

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

/-! ## §7 The parsed `requires` -/

/-! ## §8 The row, its `Block`, and the parsed call -/

end FormalRV.Audit.GidneyEkera2021.HoareLoadedMulRow
