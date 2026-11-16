import FormalRV.Audit.AliceBob.Semantic.Validation.PointTop
import FormalRV.Audit.AliceBob.Semantic.Admission.TracePres

/-!
# The row of `alicebob` at the paper's RSA-2048 point, without the trace hypothesis

`PointTop.point_top_semantic` states the top row at the point of `PointTables` under the paper's
Assumption 2 and trace preservation of the lowered program. The `requires` holds at the point
(`PointRequires.point_requires_at_top_fuel`), so the source program is admitted there and its
lowering preserves trace (`Admission/TracePres.ab_tracePres`), as in Gidney2025's
`Compilation/EndToEnd`. One hypothesis is left:

* `point_tracePres`: the lowered program `topCmd uS (abACmd TR (uA uS) aenvS tbarR)` preserves
  trace.
* `point_top_semantic_e2e`: under `Assumption2 uS`, the row `abtrow` holds for the lowered program
  at the point's context: from `|0⟩` on every wire its two Fourier readouts give an Ekerå–Håstad
  good pair with probability at least 1/8.

Assumption 2 is the paper's, on the instance's ideal masked state.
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
open FormalRV.Audit.AliceBob.Semantic.Admission (ab_tracePres)

/-- **The lowered program preserves trace at the paper's point.** -/
theorem point_tracePres : TracePres (topCmd uS (abACmd TR (uA uS) aenvS tbarR)) :=
  ab_tracePres 0 pctx TR uS aenvS params tbarR pctx_values pctx_Tanf pctx_Tbar pctx_tables
    pctx_Pmod pctx_Pm1 aenvS_Tbar params_values (point_requires_at_top_fuel 0)

/-- **The row of `alicebob` at the paper's point**, under Assumption 2. -/
theorem point_top_semantic_e2e (hA2 : Assumption2 uS) :
    SemanticAt abtrow gDefs (topFuel 0 uS) pctx (uS "dim")
      (topCmd uS (abACmd TR (uA uS) aenvS tbarR)) :=
  point_top_semantic hA2 point_tracePres

#verify_clean point_tracePres
#verify_clean point_top_semantic_e2e

end FormalRV.Audit.AliceBob.Semantic.Validation
