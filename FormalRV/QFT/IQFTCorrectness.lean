import FormalRV.QFT.IQFTDef
import FormalRV.QFT.IQFTRecursiveArbitrary

/-!
# Inverse-QFT circuit correctness

This module states the correctness theorem for the inverse QFT defined in `IQFTDef`: `iqft_correct`
proves `uc_eval (IQFT n) = IQFT_matrix n` for every width `n ≥ 1`, by the recursive column argument
of `IQFTRecursiveArbitrary`. It also proves `iqft_wellTyped`, the bundle `iqft_correct_verified`,
and `QFTinv_correct`, the same equality for the framework circuit `BaseUCom.QFTinv m` that the QPE
and Shor pipeline uses.
-/

namespace FormalRV.SQIRPort

open FormalRV.Framework

/-- **Inverse QFT — circuit correctness (THE headline).**

For every `n ≥ 1`, the real inverse-QFT circuit evaluates to the ideal
inverse-QFT matrix:

  `uc_eval (IQFT n) = IQFT_matrix n`.

i.e. the bit-reversal-plus-phase-ladder circuit `real_QFTinv_layer n` is, as a
unitary, exactly `(y,x) ↦ (1/√2ⁿ)·exp(-2πi·x·y/2ⁿ)`.  Proved by induction on `n`
(column-by-column) — no approximation, no axiom. -/
theorem iqft_correct (n : Nat) (hn : 0 < n) :
    FormalRV.Framework.uc_eval (IQFT n) = IQFT_matrix n :=
  uc_eval_real_QFTinv_layer_eq_IQFT_matrix n hn

/-- **Inverse QFT — well-typed.** `IQFT n` uses only qubits `< n`. -/
theorem iqft_wellTyped (n : Nat) (hn : 0 < n) :
    UCom.WellTyped n (IQFT n) :=
  wellTyped_real_QFTinv_layer n hn

/-- **Inverse QFT — verified bundle (correctness AFTER well-typedness).** The
single circuit `IQFT n` is simultaneously `WellTyped` on `n` qubits and equal,
as a unitary, to the ideal `IQFT_matrix n`. -/
theorem iqft_correct_verified (n : Nat) (hn : 0 < n) :
    UCom.WellTyped n (IQFT n)
    ∧ FormalRV.Framework.uc_eval (IQFT n) = IQFT_matrix n :=
  ⟨iqft_wellTyped n hn, iqft_correct n hn⟩

/-- **Framework bridge.** The framework-level `BaseUCom.QFTinv m` (the object the
QPE / Shor pipeline plugs into its measurement basis) also evaluates to the
ideal `IQFT_matrix m`. -/
theorem QFTinv_correct (m : Nat) (hm : 0 < m) :
    FormalRV.Framework.uc_eval (FormalRV.Framework.BaseUCom.QFTinv m : BaseUCom m)
      = IQFT_matrix m :=
  uc_eval_QFTinv_eq_IQFT_matrix m hm

end FormalRV.SQIRPort
