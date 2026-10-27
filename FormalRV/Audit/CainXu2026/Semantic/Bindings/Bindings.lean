/-
  FormalRV.Audit.CainXu2026.Semantic.Bindings — the artifact, bound — `prog_env`, `qparmspec_defs`, and the census pin.
-/
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamBinding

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

/-! ## §1 THE FILE, BOUND -/

prog_env cxGadgets from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
qparmspec_defs cxDefs from "FormalRV/Audit/CainXu2026/CainXu2026.prog"

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
