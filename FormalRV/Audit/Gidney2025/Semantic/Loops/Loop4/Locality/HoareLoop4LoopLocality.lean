import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepAvoids

/-! Retained inter-iteration locality module boundary.

Reviewed proofs using callee-body locality, and their dependent claims,
were removed on 2026-09-25. Whole-parent composition remains open.
See the semantic gap map for the remaining assertion-based proof work. -/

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
