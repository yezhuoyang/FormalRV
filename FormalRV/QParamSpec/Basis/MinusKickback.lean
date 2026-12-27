import FormalRV.Core.PadAction.PadActionGateEntry.EntryFormulaAndBasisAction
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge
import FormalRV.Core.PadAction.PadActionGateEntry.PhaseGateEntries
import FormalRV.Verifier.ProofGate

/-!
# The `|−⟩` state on one wire, and phase kickback into it

`minusAt dim c f` is `|−⟩` on wire `c` and the basis assignment `f` on every other wire. A `CNOT`
whose target is that wire leaves the state alone up to the sign `(−1)^{f b}` of its control
(`cnot_minusAt`, phase kickback); a `Z` on the control has the same action (`z_minusAt`), and an
`X` off the `|−⟩` wire flips its own bit (`x_minusAt`). The basis rail's `|−⟩` arm
(`Basis/Rail.lean` §14b and §14c, `toVec_tensor_minus`, `cx_minus_eigen`, `cnotCascade_minusAt`)
and the Deutsch–Jozsa example are stated against this state.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.Basis

open FormalRV.Framework

/-- `|−⟩` on wire `c`, `|f⟩` everywhere else.  `f c` is IGNORED (both branches overwrite it),
    which is what makes the update lemmas below unconditional. -/
noncomputable def minusAt (dim c : Nat) (f : Nat → Bool) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f c false)
    + ((-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) • f_to_vec dim (update f c true)

/-- `minusAt` ignores the assignment's bit on its own `|−⟩` wire. -/
theorem minusAt_update_self (dim c : Nat) (f : Nat → Bool) (v : Bool) :
    minusAt dim c (update f c v) = minusAt dim c f := by
  simp only [minusAt, update_idem]

/-- **THE KICKBACK.**  A `CNOT` whose TARGET is in `|−⟩` does not entangle: it multiplies by
    `(−1)^{control}` and leaves the state alone. -/
theorem cnot_minusAt (dim b c : Nat) (hb : b < dim) (hc : c < dim) (hbc : b ≠ c)
    (f : Nat → Bool) :
    uc_eval (BaseUCom.CNOT b c : BaseUCom dim) * minusAt dim c f
      = (if f b then (-1 : ℂ) else 1) • minusAt dim c f := by
  have hb0 : update f c false b = f b := update_neq f c b false hbc
  have hb1 : update f c true b = f b := update_neq f c b true hbc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_CNOT_proved dim b c _ hb hc hbc, update_eq, hb0, hb1, update_idem]
  by_cases h : f b
  · simp only [h, ite_eq_left, Bool.false_xor, Bool.true_xor, Bool.not_true]
    module
  · simp only [h, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.false_eq_true, ite_false]
    module

/-- …and a `Z` on the SAME control wire does exactly the same thing. -/
theorem z_minusAt (dim b c : Nat) (hb : b < dim) (hbc : b ≠ c) (f : Nat → Bool) :
    uc_eval (BaseUCom.Z b : BaseUCom dim) * minusAt dim c f
      = (if f b then (-1 : ℂ) else 1) • minusAt dim c f := by
  have hb0 : update f c false b = f b := update_neq f c b false hbc
  have hb1 : update f c true b = f b := update_neq f c b true hbc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_Z_uc_eval dim b hb, hb0, hb1]
  module

/-- An `X` off the `|−⟩` wire just flips its own bit. -/
theorem x_minusAt (dim i c : Nat) (hi : i < dim) (hic : i ≠ c) (f : Nat → Bool) :
    uc_eval (BaseUCom.X i : BaseUCom dim) * minusAt dim c f
      = minusAt dim c (update f i (!f i)) := by
  have h0 : update f c false i = f i := update_neq f c i false hic
  have h1 : update f c true i = f i := update_neq f c i true hic
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul, f_to_vec_X_uc_eval dim i hi,
    h0, h1, update_comm f c i false (!f i) (Ne.symm hic),
    update_comm f c i true (!f i) (Ne.symm hic)]

end FormalRV.QParamSpec.Basis

#verify_clean FormalRV.QParamSpec.Basis.minusAt_update_self
#verify_clean FormalRV.QParamSpec.Basis.cnot_minusAt
#verify_clean FormalRV.QParamSpec.Basis.z_minusAt
#verify_clean FormalRV.QParamSpec.Basis.x_minusAt
