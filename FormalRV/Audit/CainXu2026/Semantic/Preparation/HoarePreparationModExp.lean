import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInput

/-! The preparation family: the `nA + ehL` Hadamarded exponent bits and both finite coset seeds,
each with the uniform amplitude of the prepared superposition. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.HoarePreparationModExp

/-- the prepared labels: the Hadamarded exponent word and both coset seeds -/
abbrev ExpIndex (v : String → Nat) :=
  (Fin (2 ^ (v "nA" + v "ehL")) × Fin (2 ^ v "cm")) × Fin (2 ^ v "cm")

noncomputable abbrev preparationAmplitude (v : String → Nat) : ExpIndex v → ℂ :=
  fun _ ↦ (1 / (2 ^ v "cm" : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (v "nA" + v "ehL")

end FormalRV.Audit.CainXu2026.HoarePreparationModExp
