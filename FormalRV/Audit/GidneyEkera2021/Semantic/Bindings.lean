/-
  FormalRV.Audit.GidneyEkera2021.Semantic.Bindings — ★ THE ARTIFACT, BOUND, AND NOTHING ELSE.

  Every constant here is the elaborator reading `60_GE2021.prog` off disk.  ⚠ Each ROW's own
  `qparmspec_def` lives with the row, in its own file — `scripts/survey_basis_rows.py` scans only
  Lean files that THEMSELVES bind the `.prog`, so a row in a file with no binding would be PROVED
  AND UNCOUNTED (the defect that file's §0 note records).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParam (elabAt)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom

/-! ## §1 THE FILE, BOUND — every constant is the elaborator reading the artifact off disk -/

prog_env geGadgets from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"


/-- ★ The shape of the file, pinned, so a drifting `.prog` moves this line rather than leaving the
constants above silently rebound.  ⚠ Same number `ResourceProof.lean` pins — deliberately, so the
two halves of the audit cannot come to be about different files. -/
theorem geGadgets_count : geGadgets.length = 35 := rfl

/-- ★ `bit` — the ONE `define` more than one row here reads, so its pin lives with
the binding rather than in whichever row happened to need it first. -/
theorem ge_bit_lookup : geDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl


/-- ★★ the THREE `define`s of the runway layout — `readout` and `gRunwayAdd` both read them, so by
the rule above their pins live HERE rather than in whichever row needed them first.

⚠⚠ `SExpr.evalF`'s `.app` arm resolves a `define` through `geDefs.find?`, and **A `define` THAT
DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY** — a renamed or deleted `pieceCount` would not make a
row FALSE, it would collapse every band to width `0` and make the row VACUOUS.  These three `rfl`s
are what turn that into a red build. -/
def geRegWidthBody : SExpr :=
  (SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul
    (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))

def gePieceCountBody : SExpr := SExpr.app "ceilDiv" [.var "bits", .var "gSep"]

def geCeilDivBody : SExpr := (((SExpr.var "x").add (.var "y")).sub (.lit 1)).fdiv (.var "y")

theorem ge_regWidth_lookup : geDefs.find? (fun p => p.1 == "regWidth")
    = some ("regWidth", { params := ["bits", "gSep", "pieceLen"], body := geRegWidthBody }) := rfl

theorem ge_pieceCount_lookup : geDefs.find? (fun p => p.1 == "pieceCount")
    = some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }) := rfl

theorem ge_ceilDiv_lookup : geDefs.find? (fun p => p.1 == "ceilDiv")
    = some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }) := rfl


end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
