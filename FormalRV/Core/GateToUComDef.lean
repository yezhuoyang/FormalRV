import FormalRV.Core.Gate
import FormalRV.Core.QuantumGate

/-!
# Structural translation of the `Gate` IR into `BaseUCom`

This module defines `Gate.toUCom`, the purely structural translation of the reversible `Gate` IR into
`BaseUCom dim` (`I`, `X`, `CX`, `CCX` map to their direct analogues and `Gate.seq` to `UCom.seq`), with the
`rfl` unfolding lemmas `Gate.toUCom_I`, `Gate.toUCom_X`, `Gate.toUCom_CX`, `Gate.toUCom_CCX` and
`Gate.toUCom_seq`. It imports only the Core IRs, so the `Resource/` counting layer can bridge `Gate`-level
counts to `BaseUCom`/`BaseCom` counts without importing the arithmetic, gadget or optimizer layers. The
semantic preservation theorems (well-typedness, `uc_eval` of optimized circuits, the optimizer bridges) live
in `FormalRV.Arithmetic.GateToUCom`, which imports this module.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- Translate a BQ-Algo `Gate` into a `BaseUCom dim`. Identity, X, CNOT,
    and Toffoli have direct analogs; `Gate.seq` becomes `UCom.seq`.
    Marked `noncomputable` because `BaseUCom` carries real-valued
    matrix data downstream. -/
noncomputable def Gate.toUCom (dim : Nat) : Gate → BaseUCom dim
  | Gate.I            => BaseUCom.ID 0
  | Gate.X q          => BaseUCom.X q
  | Gate.CX c t       => BaseUCom.CNOT c t
  | Gate.CCX a b c    => BaseUCom.CCX a b c
  | Gate.seq g₁ g₂    => UCom.seq (Gate.toUCom dim g₁) (Gate.toUCom dim g₂)

/-! ## Structural unfolding lemmas (rfl-trivial) -/

@[simp] theorem Gate.toUCom_I (dim : Nat) :
    Gate.toUCom dim Gate.I = (BaseUCom.ID 0 : BaseUCom dim) := rfl

@[simp] theorem Gate.toUCom_X (dim q : Nat) :
    Gate.toUCom dim (Gate.X q) = (BaseUCom.X q : BaseUCom dim) := rfl

@[simp] theorem Gate.toUCom_CX (dim c t : Nat) :
    Gate.toUCom dim (Gate.CX c t) = (BaseUCom.CNOT c t : BaseUCom dim) := rfl

@[simp] theorem Gate.toUCom_CCX (dim a b c : Nat) :
    Gate.toUCom dim (Gate.CCX a b c) = (BaseUCom.CCX a b c : BaseUCom dim) :=
  rfl

@[simp] theorem Gate.toUCom_seq (dim : Nat) (g₁ g₂ : Gate) :
    Gate.toUCom dim (Gate.seq g₁ g₂)
      = UCom.seq (Gate.toUCom dim g₁) (Gate.toUCom dim g₂) := rfl

end FormalRV.Arithmetic
