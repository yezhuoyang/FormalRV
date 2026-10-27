import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamBinding

/-!
# The GE2021 source bound: gadget and define tables

This module binds `GE2021.prog` through the elaborator reading it off disk: `geGadgets` is its gadget
table and `geDefs` its `define` table. It pins `bit`, the one define more than one row reads
(`ge_bit_lookup`), and states the bodies of the runway-layout defines that `readout` and `gRunwayAdd`
both read (`geRegWidthBody`, `geSlotWidthBody`, `gePieceCountBody`, `geCeilDivBody`). Each row's own
`qparmspec_def` lives with that row, in its own module.

## Why the layout defines are pinned

`SExpr.evalF` resolves a `define` through `geDefs.find?`, and a `define` that does not resolve evaluates
to `0`. A renamed or deleted `pieceCount` would not make a row false; it would collapse every band to
width `0` and make the row vacuous, so the rows pin these bodies by `rfl`.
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

/-! ## §1 THE FILE, BOUND — every constant is the elaborator reading the artifact off disk -/

prog_env geGadgets from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"


/-- `bit` — the ONE `define` more than one row here reads, so its pin lives with
the binding rather than in whichever row happened to need it first. -/
theorem ge_bit_lookup : geDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl


/-- the THREE `define`s of the runway layout — `readout` and `gRunwayAdd` both read them, so by
the rule above their pins live HERE rather than in whichever row needed them first.

`SExpr.evalF`'s `.app` arm resolves a `define` through `geDefs.find?`, and **A `define` THAT
DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY** — a renamed or deleted `pieceCount` would not make a
row FALSE, it would collapse every band to width `0` and make the row VACUOUS.  These three `rfl`s
are what turn that into a red build. -/
def geRegWidthBody : SExpr :=
  (SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul
    (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))

/-- `pieceCount(bits, gSep)*(pieceLen + 1)`: GE2021's `regWidth` (the data pieces and one fold-carry
slot per piece) and `outWidth` (the shared lookup-output area). `geRegWidthBody` above is the
`P·(2L+1)` width CainXu2026's source still declares. -/
def geSlotWidthBody : SExpr :=
  (SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul ((SExpr.var "pieceLen").add (.lit 1))

def gePieceCountBody : SExpr := SExpr.app "ceilDiv" [.var "bits", .var "gSep"]

def geCeilDivBody : SExpr := (((SExpr.var "x").add (.var "y")).sub (.lit 1)).fdiv (.var "y")

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
