import FormalRV.QParamSpec.Hoare
import FormalRV.Shor.ProgramAdapters.BaseComCPTP

/-!
# Physical-state preservation at the Hoare boundary

This adapter uses the existing `ComOK`, positivity and trace-preservation proofs. It does
not claim complete positivity. A complete program certificate must establish `ComOK` and
an admissible normalized input; a support predicate alone does not exclude the zero matrix.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open scoped ComplexOrder

def ValidState {dim : Nat} (ρ : DensityMat dim) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

theorem validState_preserved {dim : Nat} {C : BaseCom dim} (h : ComOK C) :
    Triple ValidState C ValidState := fun ρ hp ↦
  ⟨c_eval_psd_preserving C ρ hp.1, (c_eval_trace_preserving h ρ).trans hp.2⟩

theorem validState_ne_zero {dim : Nat} {ρ : DensityMat dim} (h : ValidState ρ) : ρ ≠ 0 := by
  intro hz
  have ht := h.2
  rw [hz, Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- Strengthen a mathematical triple with independently proved physical validity. -/
theorem invariantTriple_of_comOK {dim : Nat} {P Q : Predicate dim} {C : BaseCom dim}
    (hwell : ComOK C) (h : Triple P C Q) : InvariantTriple ValidState P C Q := by
  intro ρ hp
  exact ⟨validState_preserved hwell ρ hp.1, h ρ hp.2⟩

/-- A well-formed complete program cannot discharge a contract by annihilating its input. -/
theorem output_ne_zero {dim : Nat} {C : BaseCom dim} (hwell : ComOK C)
    {ρ : DensityMat dim} (hρ : ValidState ρ) : c_eval C ρ ≠ 0 :=
  validState_ne_zero (validState_preserved hwell ρ hρ)

end FormalRV.QParamSpec.Hoare
