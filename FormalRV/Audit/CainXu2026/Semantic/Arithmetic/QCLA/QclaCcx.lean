import FormalRV.Audit.CainXu2026.Semantic.Preparation.Prep

/-!
# Cain–Xu CCX band row: parsed `qclaInitG`

This module binds the parsed `qclaInitG` block of `CainXu2026.prog` as `cxInitGReq`, the first row
whose `ensures` nests one `define` inside another. The row on the band fold is not proved in this
module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Core.BaseCom

qparmspec_def cxInitGReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInitG"

end FormalRV.Audit.CainXu2026.SemanticProof
