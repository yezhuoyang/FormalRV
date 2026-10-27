import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepAvoids

/-!
# Inter-iteration locality module boundary of the fourth loop

This module keeps the fourth loop's inter-iteration locality module boundary and declares nothing in its
namespace `HoareLoop4LoopLocality`. It contains no proof that uses callee-body locality, and none of the
claims that depended on such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopLocality

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepCells (Layout lk relW relWH)
open HoareLoop4StepLowering
open HoareLoop4StepCoherent (seps bands flag_eq flagW_eq mx1Base)
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)


open FormalRV.QParamSpec.BasisCZ FormalRV.QParamSpec.BasisAsc



end FormalRV.Audit.Gidney2025.HoareLoop4LoopLocality
