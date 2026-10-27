/-
  FormalRV.Core.GateToUComDef — the PURE structural translation `Gate.toUCom`
  (BQ-Algo `Gate` IR → Framework `BaseUCom`) and its `rfl` unfolding lemmas.

  This is the Core-safe home for the translation function so that the `Resource/`
  counting layer can bridge `Gate`-level counts to `BaseUCom`/`BaseCom` counts
  WITHOUT importing the Arithmetic/gadget/optimizer layer (the Resource charter —
  see `FormalRV/Resource/README.md` and `scripts/checks/check_layering.py` R3 — forbids
  counters from seeing gadget builders or proofs).

  It imports ONLY the Core IRs.  The heavier SEMANTIC preservation theorems
  (`uc_eval (toUCom (optimize_full g)) = …`, well-typedness, the CCX/I optimizer
  bridges) stay in `FormalRV.Arithmetic.GateToUCom`, which re-imports this module
  (so every existing consumer of `Gate.toUCom` is unaffected — same fully-qualified
  name `FormalRV.BQAlgo.Gate.toUCom`).
-/
import FormalRV.Core.Gate
import FormalRV.Core.QuantumGate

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
