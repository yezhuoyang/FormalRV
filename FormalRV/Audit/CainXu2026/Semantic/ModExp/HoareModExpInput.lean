import FormalRV.Audit.CainXu2026.Semantic.Preparation.HoarePreparationRequires
import FormalRV.Audit.CainXu2026.Semantic.Composition.HoareProgram
import FormalRV.Audit.CainXu2026.Semantic.Preparation.CosetPrep
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareInitialState
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareModExpIQFT
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareModExpPreparationHandoff

/-!
# Cain–Xu modexp input on the prepared state

This module interprets the actual Cain–Xu modexp input on the state produced by preparation. It names the
register ends of the source tensor (`width`, `pEnd`, `wEnd`, `ancEnd`, `zoneEnd`, `expEnd`, `recEnd`),
defines `sourceWriter`, the source tensor including the extra clean ancilla band, and the `Geometry` needed
to interpret the ordered writer on a clean background (`registerWidth`, `zoneStop`, `recordStop`). The
finite amplitude family is the shared GE family; no circuit action is assumed here.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

namespace FormalRV.Audit.CainXu2026.HoareModExpInput
open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpWriters
  (familyKet familyKet_density writerFamily familyContext familyValues family_lookup familyIndices)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpContractUse
  (amplitudeContext sourceIndex sourceIndex_injective)
open FormalRV.Audit.GidneyEkera2021.HoareModExpPreparationHandoff
  (PreparationIndex preparationKey preparation_key_admitted)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedPreparation (preparedVector)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedNormalization (twoCosetBasis)
open FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters (rangeValue_at rangeZero_at)
open ProgramProof (cxDefs)

private def width : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]
private def pEnd : SExpr := .add (.var "pBase") width
private def wEnd : SExpr := .add (.var "wBase") width
private def ancEnd : SExpr := .add (.var "anzBase") width
private def zoneEnd : SExpr := .add (.var "addrZone")
  (.mul (.var "numWinMul") (.app "zoneStride" [.var "wExp", .var "wMul"]))
private def expEnd : SExpr := .add (.var "eBase") (.mul (.var "numMults") (.var "wExp"))
private def recEnd : SExpr := .add (.var "cb")
  (.app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
private abbrev val (x a b : SExpr) : Writer := .ketE x (.range .q a b)
private abbrev zero (a b : SExpr) : Writer := .ketConst false (.range .q a b)
private abbrev slice (a b : SExpr) : Writer := val (.shr (.var "z") a) a b

/-- The source tensor, including the extra ancilla workspace. The pins below check its shape. -/
def sourceWriter (p w : SExpr) (fresh : Bool) : Writer :=
  let a := val (.var "z") (.lit 0) (.var "pBase")
  let a := .tensor a (val p (.var "pBase") pEnd)
  let a := .tensor a (slice pEnd (.var "wBase"))
  let a := .tensor a (val w (.var "wBase") wEnd)
  let a := .tensor a (slice wEnd (.var "anzBase"))
  let a := .tensor a (zero (.var "anzBase") ancEnd)
  let a := .tensor a (slice ancEnd (.var "addrZone"))
  let a := .tensor a (zero (.var "addrZone") zoneEnd)
  let a := .tensor a (slice zoneEnd (.var "eBase"))
  let a := .tensor a (val (.var "e") (.var "eBase") expEnd)
  let a := .tensor a (slice expEnd (.var "ctrlIdx"))
  let a := .tensor a (.ketConst true (.one .q (.var "ctrlIdx")))
  let a := .tensor a (slice (.add (.var "ctrlIdx") (.lit 1)) (.var "cb"))
  let a := if fresh then .tensor a (zero (.var "cb") recEnd) else a
  .tensor a (slice recEnd (.var "dim"))

abbrev registerWidth (v : String → Nat) : Nat :=
  ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen")
abbrev zoneStop (v : String → Nat) : Nat :=
  v "addrZone" + v "numWinMul" * ResourceProof.zoneStrideN (v "wExp") (v "wMul")
abbrev recordStop (v : String → Nat) : Nat := v "cb" +
  ResourceProof.measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul")

/-- Geometry needed only to interpret the ordered writer on a clean background. -/
structure Geometry (v : String → Nat) : Prop where
  width_admitted : 1 ≤ v "bits" + v "gSep"
  bits_fit : v "bits" ≤ registerWidth v
  data_order : v "pBase" + registerWidth v ≤ v "wBase"
  work_ancilla : v "wBase" + registerWidth v ≤ v "anzBase"
  ancilla_zone : v "anzBase" + registerWidth v ≤ v "addrZone"
  zones_exponent : zoneStop v ≤ v "eBase"
  exponent_control : v "eBase" + v "numMults" * v "wExp" ≤ v "ctrlIdx"
  control_records : v "ctrlIdx" < v "cb"
  records_fit : recordStop v ≤ v "dim"

end FormalRV.Audit.CainXu2026.HoareModExpInput
