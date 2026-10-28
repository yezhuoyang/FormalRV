import FormalRV.Audit.CainXu2026.Semantic.Preparation.Prep

/-!
# Cain–Xu CCX band row: parsed `qclaInitG`

This module binds the parsed `qclaInitG` block of `CainXu2026.prog` as `cxInitGReq`, the first row whose
`ensures` nests one `define` inside another. The row on the band fold is not proved in this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxInitGReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInitG"

end FormalRV.Audit.CainXu2026.SemanticProof
