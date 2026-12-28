import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
-- for `kb_measureBandAt` / `BitAt` — the bit-general transport `readout` needs.
import FormalRV.Examples.Grover.Readout
-- for `specTriple_of_expMeasure`, the shared driver for `gExpAllMeasure`'s row.
import FormalRV.QParamSpec.Basis.MeasBasis

/-!
# GE2021 measuring rows: the parsed `readout` body

This module covers the two measuring rows of `GE2021.prog`, `readout` and `gExpAllMeasure`. It
parses the `gExpAllMeasure` specification as `geEMReq`, defines the address expressions `roBEg` and
`roNEg` and the verbatim loop `roLoop`, and pins `ro_is_the_parse`: the parsed `readout` body is
`roLoop`. The parsed readout preserves a fixed data word and writes it into fresh physical record
cells; `ReadoutOutcomes` builds on the pin, and the `regWidth` definitions the row reads live in
`Semantic.Bindings`.

## Requirements and shared drivers

Neither row is provable without the separation conjuncts in its `requires` that mention the record
base `cb`. `kb_measureBandAt` and `BitAt` give the bit-general transport `readout` needs.
`gExpAllMeasure` coincides with `CainXu2026.prog`'s `cxExpMeasure` except that the latter also
copies each bit to a register, so its row is an instance of the shared driver
`specTriple_of_expMeasure`.
-/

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
-- `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisAncillaFreshness (BitAt bitAt_pureOf)
open FormalRV.Examples.Grover.Readout (kb_measureBandAt)
open FormalRV.QParamSpec.BasisMeasBasis

qparmspec_def geEMReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gExpAllMeasure"

/-! The parsed readout preserves a fixed data word and writes it into fresh physical
record cells. Its quantum, classical and probability columns are proved together in
`HoareReadoutDischarge`. `ReadoutOutcomes` has the version for a prepared basis state. -/

/-! ### §4a The parse pins — the gadget body -/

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

/-! ### §4b The row

The row is proved in `Semantic/Readout/Outcomes/ReadoutOutcomes.lean` from the loop's channel,
which carries the record slots as ordinary wires; the Born column follows from the same support
fact. -/

/-! ### §4c The three `define`s `regWidth` stands on

`regWidth`, `pieceCount` and `ceilDiv` — and their three `rfl` lookup pins — are in
`Semantic.Bindings`, because `gRunwayAdd`'s row reads them too. -/

/-! GE2021's `gExpAllMeasure` measures each exponent bit into its record and resets it;
CainXu2026's `cxExpMeasure` also copies it to a register. -/

end FormalRV.Audit.GidneyEkera2021.SemanticProof
