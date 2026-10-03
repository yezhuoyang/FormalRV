import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfAddBackConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfLoadedCore

/-! The live lookup through conditional add-back, from clean original work bands.
Product preparation, subtraction, product release and add-back consume source rows.
The inline ANF table and vent retain their lowered semantics. The X-readout source
contract and the parsed third-step wrapper remain explicit open dependencies. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareAnfMiddleConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1Lowering (mxBase relBase releaseCommand)
open HoareLoop1AdderContract (recordBase)
open HoareAnfCleanupConsume (values)
open HoareAnfSubCleanup (cleanup)
open HoareAnfAddBackConsume (backBase backValues core)
open HoareModAddBackPlacement (Layout command)
open HoareModAddBackFamily (label)
open HoareModAddBackChain (wrap result)
open HoareAddNoCarryLabels (addAct)
open ResourceProof (gDefs)
open TransplantedLeafSpecs.Row (gDefsHere)
open TableLoop (tblAllCom)

noncomputable def load (v : String → Nat) (j : Nat) (aenv : ArrEnv) (f : Nat → Bool) :=
  HoareAnfLookupPrefix.loaded (v "w1") (v "D") (v "dlogBase") (v "addrBase")
    (v "ppBase") (v "tOff" + j * 2 ^ v "w1") (arrAt aenv "Tanf") f

def word (v : String → Nat) (j : Nat) (aenv : ArrEnv) (ad b : Nat) : Nat :=
  (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w1") (v "D")
    (v "tOff" + j * 2 ^ v "w1") ad (2 ^ v "w1") + b) % 2 ^ v "D"


end FormalRV.Audit.Gidney2025.HoareAnfMiddleConsume
