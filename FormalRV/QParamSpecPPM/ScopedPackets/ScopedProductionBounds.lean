import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProductionCore
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRunLoops
import FormalRV.QParamSpecPPM.ScopedPackets.RzLadderPacket

/-!
# Scalar summaries for structural production clients

This module gives scalar summaries for clients of structural production, reusing the fold recurrences:
exact regions stay exact (`Bounds.seq_error_zero`, `Bounds.loop_error_zero`) and unit-amplification
approximation errors add (`Bounds.loop_unit`, `Bounds.loop_constant`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedProductionCore

open FormalRV.QParamSpecPPM.Junk

theorem Bounds.seq_error_zero (a b : Bounds) (ha : a.error = 0) (hb : b.error = 0) :
    (a.seq b).error = 0 := by simp [Bounds.seq, ha, hb]

theorem Bounds.loop_error_zero (b : Nat → Bounds) (n : Nat) (h : ∀ k, (b k).error = 0) :
    (Bounds.loop b n).error = 0 := by
  simp only [Bounds.loop, h, ScopedCheckedRunLoops.zero_error]

theorem Bounds.loop_unit (ε : Nat → ℝ) (n : Nat) :
    Bounds.loop (fun k ↦ ⟨ε k, 1, 1, 1⟩) n =
      ⟨((List.range n).map ε).sum, 1, 1, 1⟩ := by
  simp [Bounds.loop, errorFoldL_one, RzLadderPacket.amp_one]

theorem Bounds.loop_constant (ε : ℝ) (n : Nat) :
    Bounds.loop (fun _ ↦ ⟨ε, 1, 1, 1⟩) n = ⟨(n : ℝ)*ε, 1, 1, 1⟩ := by
  simp [Bounds.loop_unit]

#verify_clean Bounds.seq_error_zero
#verify_clean Bounds.loop_error_zero
#verify_clean Bounds.loop_unit
#verify_clean Bounds.loop_constant

end FormalRV.QParamSpecPPM.ScopedProductionCore
