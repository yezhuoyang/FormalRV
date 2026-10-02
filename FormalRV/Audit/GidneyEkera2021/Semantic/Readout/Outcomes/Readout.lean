/-
  FormalRV.Audit.GidneyEkera2021.Semantic.Readout — the two MEASURING rows, `readout` and
  `gExpAllMeasure`.

  ⚠ Both were FALSE as written until `02893ce9`: neither `requires` mentioned `cb`.  The
  separation conjuncts are what makes either provable.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
-- for `kb_measureBandAt` / `BitAt` — the BIT-GENERAL transport `readout` needs.
import FormalRV.Examples.Grover.Readout
-- for `specTriple_of_expMeasure` — `gExpAllMeasure` is BYTE-IDENTICAL to
-- `CainXu2026.prog`'s `cxExpMeasure`, so the row is an INSTANTIATION of the shared
-- driver, not a second proof.
import FormalRV.QParamSpec.Basis.MeasBasis
open FormalRV.QParamSpec.BasisAncillaFreshness
open FormalRV.QParamSpec.BasisZeroAt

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
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisAncillaFreshness (BitAt bitAt_pureOf)
open FormalRV.Examples.Grover.Readout (kb_measureBandAt)
open FormalRV.QParamSpec.BasisMeasBasis

qparmspec_def geEMReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gExpAllMeasure"

/-! The parsed readout preserves a fixed data word and writes it into fresh physical
record cells. Its quantum, classical and probability columns are proved together in
`HoareReadoutDischarge`; the older prepared-state adapters remain in `ReadoutOutcomes`. -/

/-! ### §4a THE PARSE PINS — the gadget body -/

def roBEg : GExpr :=
  (GExpr.var "pBase").add
    ((GExpr.mod (.var "numMults") (.lit 2)).mul ((GExpr.var "wBase").sub (.var "pBase")))

def roNEg : GExpr :=
  ((((GExpr.var "bits").add (.var "gSep")).sub (.lit 1)).div (.var "gSep")).mul
    ((GExpr.var "pieceLen").add (.lit 1))

/-- the parsed body, verbatim. -/
def roLoop : Circ :=
  Circ.forRange "i" (.lit 0) roNEg
    (Circ.measure (roBEg.add (.var "i")) ((GExpr.var "cb").add (.var "i")))

theorem ro_is_the_parse :
    (GadgetEnv.find geGadgets "readout").map (·.body) = some roLoop := rfl

/-! ### §4b THE ROW — RELOCATED 2026-08-31

⚠ `readout_correct` proved the OLD `ensures` (quantum band only) through a `BitAt` route whose
hypothesis EXCLUDED the record slots (`hq : q ≠ cb + x`) — so it cannot be extended to the repaired
column, by construction.  The row is now proved in
`FormalRV/Audit/GidneyEkera2021/Semantic/ReadoutOutcomes.lean` from the loop's CHANNEL, which
carries the record slots as ordinary wires; and the Born column falls out of the SAME support fact.
-/

/-! ### §4c THE THREE `define`s `regWidth` STANDS ON

★ `regWidth`, `pieceCount` and `ceilDiv` — and their three `rfl` lookup pins — live in
`Semantic.Bindings`.  They moved there when `gRunwayAdd` became the second row to read them, which
is the rule that file's header states: a pin more than one row needs belongs with the binding.
They are rewritten into the evaluations below exactly as before. -/

/-! ⚠ `readout_is_satisfiable` (the anti-vacuity witness at `bits=1, gSep=1, pieceLen=1`,
`numMults=1`) instantiated the OLD row and moved with it — see `ReadoutOutcomes.lean`. -/

/-! GE2021's `gExpAllMeasure` measures each exponent bit into its record and resets it;
CainXu2026's `cxExpMeasure` also copies it to a register. -/

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
