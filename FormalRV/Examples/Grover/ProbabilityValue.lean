import FormalRV.Examples.Grover.ProbabilityEval
import FormalRV.Examples.Grover.OddBinomial

set_option autoImplicit false

namespace FormalRV.Examples.Grover.ProbabilityFormula

open FormalRV.QParamSpec.QParamSpec
open scoped BigOperators

theorem amplitude_eq (n k : Nat) :
    (∑ j ∈ Finset.range (k+1), coefficient n k j) =
      Real.sin ((2*(k:ℝ)+1)*Spec.groverAngle n) := by
  simpa only [coefficient, Spec.L3.sin_groverAngle, Spec.L3.cos_groverAngle] using
    (OddBinomial.sine (Spec.groverAngle n) k).symm

/-- The actual source file's recursive spelling denotes the previously proved Grover value.
The exact sufficient fuel bound is exposed; no source probability equality is assumed. -/
theorem probability_eq (fuel : Nat) (c : Ctx) (n k : Nat)
    (hf : 2*k+4 ≤ fuel) (hn : c.lookupVar "n" = (n:ℂ)) (hk : c.lookupVar "k" = (k:ℂ)) :
    SExpr.evalF grDefs fuel c (.app "groverProb" [.var "n",.var "k"]) =
      Complex.ofReal (Spec.groverProb n k) := by
  have h := probability_value (fuel-(2*k+4)) c n k hn hk
  rw [Nat.sub_add_cancel hf,amplitude_eq] at h
  exact h

theorem fuel_64_bound (k : Nat) : 2*k+4 ≤ 64 ↔ k ≤ 30 := by omega

#verify_clean FormalRV.Examples.Grover.ProbabilityFormula.amplitude_eq
#verify_clean FormalRV.Examples.Grover.ProbabilityFormula.probability_eq
#verify_clean FormalRV.Examples.Grover.ProbabilityFormula.fuel_64_bound

end FormalRV.Examples.Grover.ProbabilityFormula
