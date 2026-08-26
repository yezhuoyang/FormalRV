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


end FormalRV.Audit.GidneyEkera2021.SemanticProof
