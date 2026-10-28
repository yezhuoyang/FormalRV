import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductSpectatorAction
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAnfReadoutRelease
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4ReleaseLabels

/-!
# Corrected ANF lookup cleanup: context values and readout records

This module defines the context `values` of the corrected ANF lookup cleanup and its readout records
`readRecords`. The cleanup's consumption of the product-release source row is not proved in this module; the
generic readout row's outcome obligation remains separately explicit.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareAnfCleanupConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Basis (mix)
open HoareLoop1Lowering (mxBase mxCommand ventCommand)
open HoareAnfReadoutRelease (cleared)
open HoareProductSuperpositionConsume (canonical)
open HoareProductReleaseConsume (endRecord records records_mem)
open HoareLoop4ReleaseLabels (product_congr_bits)
open TransplantedLeafSpecs.Row (gDefsHere)
open GidneyEkera2021.SemanticProof (ppUpto)
open LookupPP (relAct)

def values (v : String → Nat) (cb : Nat) : String → Nat
  | "k" => v "w1"
  | "cb" => cb
  | n => v n

def readRecords (v : String → Nat) (j : Nat) : List Nat :=
  (List.range (v "D")).map (fun k ↦ mxBase v j + k)


end FormalRV.Audit.Gidney2025.HoareAnfCleanupConsume
