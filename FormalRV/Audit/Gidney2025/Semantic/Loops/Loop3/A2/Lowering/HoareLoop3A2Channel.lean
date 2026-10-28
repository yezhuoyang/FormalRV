import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Parameters
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentCopies

/-!
# A2 candidate channel: callee values and output label

This module sets up the coherent evaluation of the actual eleven-statement candidate: the release and
add-back callee values (`releaseValues`, `backValues`) and the channel's output label `output`, the
uncopied add-back label of the loaded core carrying the result word. The source cascade, product,
subtraction, release and conditional add-back rows are the ones the evaluation consumes; readout
source-row consumption and the candidate assertion writers remain open.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Channel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (values backBase productC subtractC releaseC backC command)
open HoareLoop3CoherentCopies (copied uncopied copied_off)
open HoareLoop3A2Parameters (sub_base release_base back_base persistent)
open HoareModAddBackFamily (label)
open HoareModAddBackChain (wrap result)
open ResourceProof (gDefs)
open TransplantedLeafSpecs.Row (gDefsHere)

def releaseValues (v : String → Nat) :=
  HoareAnfCleanupConsume.values (values v) (HoareLoop1Lowering.relBase (values v) 0)

def backValues (v : String → Nat) :=
  HoareAnfAddBackConsume.backValues (values v) 0 (v "modulus") (v "rslot" - backBase v)

noncomputable def output (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool)
    (ad b m : Nat) : Nat → Bool :=
  uncopied v (label (v "helpBase") (v "ell") (backBase v) (v "rslot" - backBase v)
    (bitWord (HoareAnfAddBackConsume.core (values v)
      (HoareAnfMiddleConsume.load (values v) 0 aenv (copied v f))) (v "dim"))
    (result (v "ell") (v "modulus") (HoareAnfMiddleConsume.word (values v) 0 aenv ad b)) m)


end FormalRV.Audit.Gidney2025.HoareLoop3A2Channel
