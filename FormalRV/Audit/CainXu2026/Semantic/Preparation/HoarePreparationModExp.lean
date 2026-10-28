import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInput

/-!
# Cain–Xu preparation family

This module defines the preparation family of the Cain–Xu program: `ExpIndex` is the prepared label (the
`nA + ehL` Hadamarded exponent word and both finite coset seeds), and `preparationAmplitude` the uniform
amplitude of the prepared superposition at each label.
-/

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
