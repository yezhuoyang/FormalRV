import FormalRV.PauliRotation.Compiler.GateBridge
import FormalRV.Arithmetic.ModularAdder.Cuccaro.TimeCount

/-!
# Cuccaro-style modular adders compiled to Pauli rotations

This module compiles to Pauli rotations, through `GateBridge`, the clean Cuccaro and SQIR-style
modular adder `(x + c) mod N` (`cuccaroModAddRot`) and its controlled form
(`cuccaroCtrlModAddRot`, from `sqir_style_controlledModAddConst_gate`), the per-bit primitive that
the verified multiplier and Shor stack. The T-count theorems `cuccaroModAddRot_countPi8` and
`cuccaroCtrlModAddRot_countPi8` carry the family's `if c = 0` dispatch, where the `c = 0` case is
the identity with zero rotations, and `cuccaroModAddRot_denote_3` is a correctness instance at 3
bits.
-/

namespace FormalRV.PauliRotation

open FormalRV.PPM.Prog
open FormalRV.Resource
open FormalRV.Arithmetic

/-! ## §1. The clean modular add-constant `(x + c) mod N`. -/

/-- The clean Cuccaro-style modular adder as a rotation program. -/
def cuccaroModAddRot (bits N c : Nat) : RotProg :=
  gateRotSchedule (sqir_style_modAddConst_clean_gate bits N c)

/-- **Rotation T-count = `56·bits`** (`0` when `c = 0`), all sizes. -/
theorem cuccaroModAddRot_countPi8 (bits N c : Nat) :
    countPi8 (cuccaroModAddRot bits N c)
      = if c = 0 then 0 else 56 * bits := by
  rw [cuccaroModAddRot, gateRotSchedule_countPi8,
      tcount_cuccaro_style_modAddConst_clean_gate]

/-- Correctness instance (3 bits, `(x + 2) mod 5`). -/
theorem cuccaroModAddRot_denote_3 :
    RotProg.denote (width (sqir_style_modAddConst_clean_gate 3 5 2))
        (cuccaroModAddRot 3 5 2)
      = seqDenote _ (gateRots (sqir_style_modAddConst_clean_gate 3 5 2)) :=
  gateRotSchedule_denote _ _ (by decide) (Nat.le_refl _)

/-! ## §2. The CONTROLLED modular add-constant (ModMult's per-bit primitive). -/

/-- The controlled Cuccaro-style modular adder as a rotation program. -/
def cuccaroCtrlModAddRot (bits q_start N c controlIdx flagPos : Nat) : RotProg :=
  gateRotSchedule
    (sqir_style_controlledModAddConst_gate bits q_start N c controlIdx flagPos)

/-- **Rotation T-count = `56·bits`** (`0` when `c = 0`) — the per-bit cost
whose `bits`-fold forward+uncompute stack is ModMult's `112·bits²`. -/
theorem cuccaroCtrlModAddRot_countPi8
    (bits q_start N c controlIdx flagPos : Nat) :
    countPi8 (cuccaroCtrlModAddRot bits q_start N c controlIdx flagPos)
      = if c = 0 then 0 else 56 * bits := by
  rw [cuccaroCtrlModAddRot, gateRotSchedule_countPi8,
      tcount_cuccaro_style_controlledModAddConst_gate]

end FormalRV.PauliRotation
