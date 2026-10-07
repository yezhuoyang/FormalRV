import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Contracts.HoareArithmeticAdmission
import FormalRV.Audit.CainXu2026.Semantic.Preparation.HoarePreparationModExp
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInputLayout
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpTables

/-! The six-statement chain's output is the per-bit inverse QFT of the arithmetic reference: the
`nA + ehL` exponent wires are read one bit at a time (`cxIQFTRead(1, expWire, p, nA)`). -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareFourierReference
open FormalRV.Framework Matrix
open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqftMat)
open HoareArithmeticReference

noncomputable def fourierDensity (v : String → Nat) (T : Nat → Nat) : DensityMat (v "dim") :=
  let U := giqftMat (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "nA")
  let ψ : Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ := arithmeticVector v T
  U * (ψ * ψᴴ) * Uᴴ

end FormalRV.Audit.CainXu2026.HoareFourierReference
