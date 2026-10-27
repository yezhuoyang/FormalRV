import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamBinding

/-!
# Cain–Xu semantic lane: the artifact, bound

This module binds `CainXu2026.prog` for the semantic lane in `FormalRV.Audit.CainXu2026.SemanticProof`:
`cxGadgets` is the gadget environment parsed by `prog_env`, and `cxDefs` the `define` table parsed by
`qparmspec_defs`. The row modules of the lane, from `Cuccaro` on, read the program through these two
constants.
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

/-! ## §1 The file, bound -/

prog_env cxGadgets from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
qparmspec_defs cxDefs from "FormalRV/Audit/CainXu2026/CainXu2026.prog"

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
