import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.Measure.MeasuredOrder

/-! The coherent masked-phase source row as a universal local Hoare contract.  At spectator
scope (2026-09-16) the family names every wire — `|z⟩_q[0, dim)` first, the two bands after
it — so the `assumes` leaves nothing unnamed and the row's only side condition is the
conjugation proof (`maskedPhaseFlips_correct`) itself. -/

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
