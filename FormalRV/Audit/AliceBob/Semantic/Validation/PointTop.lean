import FormalRV.Audit.AliceBob.Semantic.Top.TopSemantic
import FormalRV.Audit.AliceBob.Semantic.Validation.PointSuccess

/-!
# The row of `alicebob` at the paper's RSA-2048 point

`Top/TopSemantic.ab_top_semantic_of_assumption2` states the top row for the lowered program under
the row's `requires`, the paper's Assumption 2, the instance's margin and trace preservation. At
the point of `PointTables` the `requires` holds (`PointRequires`, `point_requires_at_top_fuel`) and
so does the margin (`PointSuccess.point_margin`), so two hypotheses are left:

* `point_top_semantic`: under `Assumption2 uS` and trace preservation of the lowered program
  `topCmd uS (abACmd TR (uA uS) aenvS tbarR)`, the row `abtrow` holds for that program at the
  point's context: from `|0⟩` on every wire its two Fourier readouts give an Ekerå–Håstad good
  pair with probability at least 1/8.

Assumption 2 is the paper's, on the instance's ideal masked state. Trace preservation is proved
from the admission of the source program in `Admission/TracePres`, and `PointTopE2E` states the row
at the point without it.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Validation

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Descent.Passes (TracePres)
open ResourceProof (gDefs)
open FormalRV.Audit.AliceBob.Semantic.Top
open FormalRV.Audit.AliceBob.Semantic.Approx (abACmd)

/-- **The row of `alicebob` at the paper's point**, under Assumption 2 and trace preservation of the
lowered program. -/
theorem point_top_semantic (hA2 : Assumption2 uS)
    (htp : TracePres (topCmd uS (abACmd TR (uA uS) aenvS tbarR))) :
    SemanticAt abtrow gDefs (topFuel 0 uS) pctx (uS "dim")
      (topCmd uS (abACmd TR (uA uS) aenvS tbarR)) :=
  ab_top_semantic_of_assumption2 0 pctx TR uS aenvS params tbarR pctx_values pctx_recBase pctx_Tanf
    pctx_Tbar pctx_tables pctx_Pmod pctx_Pm1 aenvS_Tbar params_values (point_requires_at_top_fuel 0)
    hA2 point_margin htp

#verify_clean point_top_semantic

end FormalRV.Audit.AliceBob.Semantic.Validation
