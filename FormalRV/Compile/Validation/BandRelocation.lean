import FormalRV.Compile.Validation.CallFrame

/-!
# Relocation of a source workspace band into a target reservation

This module defines `Relocated`, the translation of a source-local workspace band into a fresh
target reservation. The width is exact (`exact_width`, `changed_width_refused`); both endpoints move
by the same nonnegative amount (`offset`, `translation`), and relocations compose (`compose`).
Global separation is checked by `DynamicFileScope`, independently of this local relocation
condition.
-/

namespace FormalRV.Compile.BandRelocation

def Relocated (source target : Nat × Nat) : Prop :=
  source.1 ≤ source.2 ∧ source.1 ≤ target.1 ∧
    target.2 = target.1 + (source.2 - source.1)

instance (source target : Nat × Nat) : Decidable (Relocated source target) := by
  unfold Relocated
  infer_instance

theorem offset (source : Nat × Nat) (base : Nat) (h : source.1 ≤ source.2) :
    Relocated source (base + source.1, base + source.2) := by
  dsimp [Relocated]
  omega

theorem exact_width (h : Relocated source target) :
    target.2 - target.1 = source.2 - source.1 := by
  obtain ⟨_, _, h⟩ := h
  omega

theorem translation (h : Relocated source target) :
    target = (target.1 - source.1 + source.1, target.1 - source.1 + source.2) := by
  obtain ⟨ho, hl, hh⟩ := h
  apply Prod.ext <;> dsimp <;> omega

theorem compose (a : Relocated source middle) (b : Relocated middle target) :
    Relocated source target := by
  obtain ⟨ha, hb, hc⟩ := a
  obtain ⟨hd, he, hf⟩ := b
  dsimp [Relocated]
  omega

theorem changed_width_refused (h : target.2 - target.1 ≠ source.2 - source.1) :
    ¬ Relocated source target := fun valid ↦ h (exact_width valid)

#verify_clean offset
#verify_clean exact_width
#verify_clean translation
#verify_clean compose
#verify_clean changed_width_refused

end FormalRV.Compile.BandRelocation
