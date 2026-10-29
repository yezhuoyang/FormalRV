import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.Audit.SharedGadgets.Semantic.Layout.HeaderDefines

/-!
# The GE2021 source bound: gadget and define tables

This module binds `GE2021.prog` through the elaborator reading it off disk: `geGadgets` is its gadget
table and `geDefs` its `define` table. It pins `bit`, the one define more than one row reads
(`ge_bit_lookup`). Each row's own `qparmspec_def` lives with that row, in its own module; the bodies of the
runway-layout defines the rows pin their tables to (`geRegWidthBody`, `geSlotWidthBody`,
`gePieceCountBody`, `geCeilDivBody`) are in `SharedGadgets/Semantic/Layout/HeaderDefines`, which this
module imports.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
-- `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom

/-! ## §1 The file, bound — every constant is the elaborator reading the artifact off disk -/

prog_env geGadgets from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"


/-- `bit` — the ONE `define` more than one row here reads, so its pin lives with
the binding rather than in whichever row happened to need it first. -/
theorem ge_bit_lookup : geDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

end FormalRV.Audit.GidneyEkera2021.SemanticProof
