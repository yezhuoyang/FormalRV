import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.Measure.MeasuredOrder

/-!
# Parameter bindings of the coherent masked-phase source row

This module fixes the parameter names of the coherent masked-phase source row (`names`: `kL`, `kH`,
`ppLow`, `ppHigh`, `tOff`, `dim`) and `Values`, the predicate that a context binds them to given numbers.
At spectator scope the row's family names every wire, `|z⟩_q[0, dim)` first and the two bands after it,
so the `assumes` leaves nothing unnamed.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareMaskedPhaseFlips

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open SemanticProof

def names : List String := ["kL", "kH", "ppLow", "ppHigh", "tOff", "dim"]
def Values (c : Ctx) (v : String → Nat) : Prop :=
  ∀ n ∈ names, c.lookupVar n = (v n : ℂ)

end FormalRV.Audit.GidneyEkera2021.HoareMaskedPhaseFlips
