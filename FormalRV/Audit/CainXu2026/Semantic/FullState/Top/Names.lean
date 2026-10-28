import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Rows

/-!
# Cain–Xu top-level row: the production spec and table

This module reads the Cain–Xu top-level spec through the production decoders. It binds the top spec as
`sTop` and pins it (`sTop_eq`), and reads the top `requires`, `ensures` and outcome event with the row's
table (`top_req_iff`, `top_ens_iff`, `top_event_eq`), together with `cxModExp`'s `requires`
(`modexp_req_of`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The top-level row: the production spec and table

`cainxu2026`'s spec is parsed from the source like every row, and its define table is production's,
so the production decoders of the top `requires` and the production success bound apply to it as
they stand. `cxModExp`'s `requires` is read with the same table. -/

namespace FormalRV.Audit.CainXu2026.CxTop

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)
open FormalRV.Audit.CainXu2026.CxFullLeaves (cxNewDefs)

qparmspec_def sTop from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cainxu2026"

theorem sTop_eq : sTop = cxTopReq := rfl

/-- the top `requires`, read with the row's table -/
theorem top_req_iff (F : Nat) (c : Ctx) :
    SProp'.holds cxNewDefs F c sTop.requires ↔ SProp'.holds cxDefs F c cxTopReq.requires :=
  Iff.rfl

/-- the top `ensures`, read with the row's table -/
theorem top_ens_iff (F dim : Nat) (c : Ctx) (ρ : DensityMat dim) :
    AssertionHolds cxNewDefs F c dim sTop.ensures ρ ↔
      AssertionHolds cxDefs F c dim cxTopReq.ensures ρ :=
  Iff.rfl

/-- the top outcome's event, read with the row's table -/
theorem top_event_eq (F dim : Nat) (c : Ctx) (ρ : DensityMat dim) :
    eventProb cxNewDefs F c dim ρ FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.eventRec =
      eventProb cxDefs F c dim ρ FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.eventRec :=
  rfl

/-- `cxModExp`'s `requires`, read with the row's table -/
theorem modexp_req_of (F : Nat) (c : Ctx)
    (h : SProp'.holds cxDefs F c
      FormalRV.Audit.CainXu2026.FrameInEnsures.cxModExpReq.requires) :
    SProp'.holds cxNewDefs F c CxME.sMEx.requires :=
  h

#verify_clean top_req_iff
#verify_clean top_ens_iff
#verify_clean top_event_eq
#verify_clean modexp_req_of

end FormalRV.Audit.CainXu2026.CxTop
