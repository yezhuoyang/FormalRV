import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfCleanupConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfSubCleanup

/-! The measured subtraction, lookup readout correction and product release as one
retained-state transition. Both arithmetic and release source rows are consumed.
The generic X-readout source outcome obligation remains a separate open dependency. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareAnfArithmeticConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1Lowering (mxBase mxCommand ventCommand relBase releaseCommand)
open HoareLoop1AdderContract (recordBase)
open HoareAnfReadoutRelease (cleared)
open HoareAnfSubCleanup (cleanup subtraction_row_transport)
open HoareAnfCleanupConsume (values readRecords)
open HoareProductReleaseConsume (endRecord records records_mem)
open HoareAddNoCarryLabels (addAct)
open ResourceProof (gDefs)
open TransplantedLeafSpecs.Row (gDefsHere)
open GidneyEkera2021.SemanticProof (ppUpto)
open LookupPP (relAct)


end FormalRV.Audit.Gidney2025.HoareAnfArithmeticConsume
