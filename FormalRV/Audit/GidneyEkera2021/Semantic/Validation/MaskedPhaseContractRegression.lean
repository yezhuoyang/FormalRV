import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseFlips

/-! A coherent source witness distinguishes the phase gadget from the identity channel.  The row
is at spectator scope (2026-09-16): the witness family has the register word `z = 0` and the two
operand pairs `(u, v) = (0, 0)` and `(1, 1)`, at the packed amplitude indices `0` and
`2^dim * (1 + 2^(2^kL) * 1) = 80`. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.MaskedPhaseContractRegression

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open SemanticProof
open FormalRV.QParamSpec.BasisCZ

def amplitude (n : Nat) : ℂ := if n = 0 ∨ n = 80 then 1 else 0
noncomputable def witness : Ctx := { mpfCtx with amps := [("α", amplitude)] }


end FormalRV.Audit.GidneyEkera2021.MaskedPhaseContractRegression
