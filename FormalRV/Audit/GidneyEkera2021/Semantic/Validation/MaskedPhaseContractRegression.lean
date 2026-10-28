import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseFlips

/-!
# Masked phase-flip row: a coherent regression witness

This module defines a coherent source witness for the masked phase-flip row at spectator scope:
`witness` extends `mpfCtx` with the amplitude `amplitude`, which is `1` at the packed indices `0` and
`2^dim * (1 + 2^(2^kL) * 1) = 80` and `0` elsewhere, that is the register word `z = 0` with the operand
pairs `(u, v) = (0, 0)` and `(1, 1)`. The witness is meant to distinguish the phase gadget from the
identity channel; this module states no theorem about it.
-/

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
